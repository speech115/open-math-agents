import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def mono (c : V → Bool) (x y : V) : ℕ :=
  if G.Adj x y ∧ c x = c y then 1 else 0

/-- Number of ordered monochromatic edges in the induced subgraph on S. -/
noncomputable def lossOn (S : Finset V) (c : V → Bool) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, mono G c x y

private noncomputable def hits (S : Finset V) (c : V → Bool) (x : V) (b : Bool) : ℕ :=
  ∑ y ∈ S, if G.Adj x y ∧ b = c y then 1 else 0

omit [Fintype V] in
private theorem insert_loss (S : Finset V) (c : V → Bool) (x : V) (fresh : x ∉ S)
    (b : Bool) :
    lossOn G (insert x S) (Function.update c x b) = lossOn G S c + 2 * hits G S c x b := by
  classical
  let f := Function.update c x b
  have old (y) (hy : y ∈ S) : f y = c y :=
    Function.update_of_ne (fun (e : y = x) => fresh (e ▸ hy)) _ _
  have diag : mono G f x x = 0 := by simp [mono]
  have xy (y) (hy : y ∈ S) : mono G f x y = if G.Adj x y ∧ b = c y then 1 else 0 := by
    simp [mono,old y hy,f]
  have yx (y) (hy : y ∈ S) : mono G f y x = if G.Adj x y ∧ b = c y then 1 else 0 := by
    rw [show mono G f y x = mono G f x y by simp [mono,G.adj_comm y x,@eq_comm Bool (f y) (f x)]]
    exact xy y hy
  have oldrow (y) (hy : y ∈ S) : (∑ z ∈ S, mono G f y z) = ∑ z ∈ S, mono G c y z :=
    sum_congr rfl fun z hz => by simp [mono,old y hy,old z hz]
  change lossOn G (insert x S) f = _
  simp only [lossOn,sum_insert fresh,diag,zero_add,sum_add_distrib]
  rw [sum_congr rfl xy, sum_congr rfl yx, sum_congr rfl oldrow]
  unfold hits
  omega

private theorem choose_color (S : Finset V) (c : V → Bool) (x : V) :
    ∃ b, 2 * hits G S c x b ≤ G.degree x := by
  classical
  have total : hits G S c x false + hits G S c x true ≤ G.degree x := by
    unfold hits
    rw [← sum_add_distrib]
    have e : (∑ y ∈ S, ((if G.Adj x y ∧ false = c y then (1:ℕ) else 0) +
        (if G.Adj x y ∧ true = c y then 1 else 0))) =
        ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      cases c y <;> by_cases a : G.Adj x y <;> simp [a]
    rw [e,sum_boole]
    exact (card_le_card (show S.filter (G.Adj x) ⊆ G.neighborFinset x from
      fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2)).trans_eq
      (G.card_neighborFinset_eq_degree x)
  by_cases h : 2 * hits G S c x false ≤ G.degree x
  · exact ⟨false,h⟩
  · exact ⟨true,by omega⟩

/-- Starting with any coloring of S, adding a vertex costs at most half its
degree, rounded down, in undirected monochromatic edges. -/
theorem extend_cut (S T : Finset V) (c : V → Bool) (h : Disjoint S T) :
    ∃ d : V → Bool, lossOn G (S ∪ T) d ≤ lossOn G S c + ∑ x ∈ T, 2 * (G.degree x / 2) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨c,by simp⟩
  | @insert x T fresh ih =>
    have sub : Disjoint S T := h.mono_right (subset_insert x T)
    obtain ⟨d,hd⟩ := ih sub
    obtain ⟨b,hb⟩ := choose_color G (S ∪ T) d x
    have hx : x ∉ S ∪ T := fun e => (mem_union.mp e).elim
      (fun a => disjoint_left.mp h a (mem_insert_self _ _)) fresh
    refine ⟨Function.update d x b,?_⟩
    rw [union_insert,insert_loss G _ _ _ hx,sum_insert fresh]
    omega

private theorem neighbor_independent (ht : G.CliqueFree 3) (u x y : V)
    (xmem : x ∈ G.neighborFinset u) (ymem : y ∈ G.neighborFinset u) : ¬ G.Adj x y :=
  fun xy => ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(G.mem_neighborFinset _ _).mp xmem,(G.mem_neighborFinset _ _).mp ymem,xy⟩)

/-- Two adjacent degree-nine vertices fix a proper coloring on eighteen vertices.
The other four add at most four undirected monochromatic edges each. -/
theorem adjacent_nines (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) {u v : V} (uv : G.Adj u v)
    (du : G.degree u = 9) (dv : G.degree v = 9) :
    ∃ c : V → Bool, lossOn G univ c ≤ 32 := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let W := A ∪ B
  let c (x : V) := decide (x ∈ A)
  have sep : Disjoint A B := disjoint_left.mpr fun x hx hy =>
    neighbor_independent G ht u v x ((G.mem_neighborFinset _ _).mpr uv) hx ((G.mem_neighborFinset _ _).mp hy)
  have good (x) (hx : x ∈ W) (y) (hy : y ∈ W) : mono G c x y = 0 := by
    rcases mem_union.mp hx with ax | bx <;> rcases mem_union.mp hy with ay | by'
    · simp [mono,neighbor_independent G ht u x y ax ay]
    · have no : y ∉ A := fun e => disjoint_left.mp sep e by'
      simp [mono,c,ax,no]
    · have no : x ∉ A := fun e => disjoint_left.mp sep e bx
      simp [mono,c,ay,no]
    · simp [mono,neighbor_independent G ht v x y bx by']
  have zero : lossOn G W c = 0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => good x hx y hy
  have four : Wᶜ.card = 4 := by
    rw [card_compl,order,show W.card = A.card + B.card from card_union_of_disjoint sep]
    simp [A,B,du,dv]
  obtain ⟨d,hd⟩ := extend_cut G W Wᶜ c disjoint_compl_right
  have cost := sum_le_sum (s := Wᶜ) (g := fun _ => 8) (fun x _ =>
    show 2 * (G.degree x / 2) ≤ 8 by have := cap x; omega)
  simp only [sum_const,four,Nat.nsmul_eq_mul] at cost
  rw [union_compl,zero] at hd
  exact ⟨d,by omega⟩

private noncomputable def arc (x y : V) : ℕ := if G.Adj x y then 1 else 0

private theorem arc_sum (x : V) : ∑ y, arc G x y = G.degree x := by
  classical
  have e : (univ.filter (fun y => G.Adj x y)) = G.neighborFinset x := by ext; simp
  simp only [arc, sum_boole, Nat.cast_id, e, SimpleGraph.card_neighborFinset_eq_degree]

/-- Putting all vertices of an independent set on one side cuts as many
edges as the sum of its vertex degrees. -/
theorem independent_identity (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    lossOn G univ (fun x => decide (x ∈ S)) + 2 * ∑ x ∈ S, G.degree x = 2 * G.edgeFinset.card := by
  classical
  let mark (x : V) := decide (x ∈ S)
  let w (x : V) : ℕ := if x ∈ S then 1 else 0
  have each (x y : V) :
      (if G.Adj x y ∧ mark x = mark y then (1 : ℕ) else 0) +
      w x * arc G x y + w y * arc G y x = arc G x y := by
    by_cases hxy : G.Adj x y
    · have hyx := hxy.symm
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact (ind x hx y hy hxy).elim
      all_goals simp [arc,mark,w,hxy,hyx,hx,hy]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [arc,hxy,hyx]
  have ordered : (∑ x, ∑ y, w x * arc G x y) = ∑ x ∈ S, G.degree x := by
    simp_rw [← mul_sum, arc_sum]
    simp [w,ite_mul]
  have reverse : (∑ x, ∑ y, w y * arc G y x) = ∑ x ∈ S, G.degree x := sum_comm.trans ordered
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => each x y)
  simp only [sum_add_distrib, ordered, reverse, arc_sum, G.sum_degrees_eq_twice_card_edges] at total
  change lossOn G univ mark + _ = _
  unfold lossOn mono
  omega

/-- When the 17-deletion bound fails at maximum degree at most nine, the
degree-nine vertices form an independent set of size at most eight. The whole
graph then has at most 92 edges. At 92 its degree sequence is forced. -/
theorem obstruction_profile (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ A.card ≤ 8 ∧ G.edgeFinset.card ≤ 92 ∧
    (G.edgeFinset.card = 92 → A.card = 8 ∧ ∀ x ∈ Aᶜ, G.degree x = 8) := by
  classical
  intro A
  have memA (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ind (x) (hx : x ∈ A) (y) (hy : y ∈ A) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨c,h⟩ := adjacent_nines G ht order cap xy ((memA _).mp hx) ((memA _).mp hy)
    exact bad ⟨c,by omega⟩
  have eight (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have a := cap x
    have b : G.degree x ≠ 9 := fun h => (mem_compl.mp hx) ((memA x).mpr h)
    omega
  have sumA : (∑ x ∈ A, G.degree x) = A.card * 9 := by
    rw [sum_congr rfl (fun x hx => (memA x).mp hx)]
    simp
  have split := sum_add_sum_compl A (fun x => G.degree x)
  rw [sumA,G.sum_degrees_eq_twice_card_edges] at split
  have ceiling := sum_le_sum (s := Aᶜ) eight
  have size : Aᶜ.card = 22 - A.card := by rw [card_compl,order]
  simp only [sum_const,size,Nat.nsmul_eq_mul] at ceiling
  have capA : A.card ≤ 22 := (card_le_univ A).trans_eq order
  have cuts := independent_identity G A ind
  rw [sumA] at cuts
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ A)) := by
    by_contra! h; exact bad ⟨_,h⟩
  have k : A.card ≤ 8 := by omega
  have m : G.edgeFinset.card ≤ 92 := by omega
  refine ⟨ind,k,m,?_⟩
  intro full
  have ka : A.card = 8 := by omega
  refine ⟨ka,?_⟩
  intro x hx
  by_contra low
  have strict := sum_lt_sum eight ⟨x,hx,lt_of_le_of_ne (eight x hx) low⟩
  simp only [sum_const,size,Nat.nsmul_eq_mul] at strict
  omega

private def Independent (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

private noncomputable def mask (A : Finset V) (x : V) := G.neighborFinset x ∩ A

private theorem mask_disjoint (ht : G.CliqueFree 3) (A : Finset V) {x y : V} (h : G.Adj x y) :
    Disjoint (mask G A x) (mask G A y) :=
  disjoint_left.mpr fun z hz hy => neighbor_independent G ht x y z
    ((G.mem_neighborFinset _ _).mpr h) (mem_inter.mp hz).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)

private theorem internal_sum (A T : Finset V) :
    (∑ x ∈ A, (mask G T x).card) = ∑ y ∈ T, (mask G A y).card := by
  classical
  have row (S : Finset V) (x : V) : (mask G S x).card = ∑ y ∈ S, arc G x y := by
    rw [show mask G S x = S.filter (G.Adj x) by ext; simp [mask,and_comm]]
    simp [arc]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [arc,G.adj_comm x y]

/-- The coloring with A and T on one side, for disjoint independent sets
A and T. Moving T across changes the cut by its total degree minus twice
the number of edges from T to A. -/
private theorem transfer (A T : Finset V) (dis : Disjoint A T)
    (ia : Independent G A) (it : Independent G T) :
    lossOn G univ (fun x => decide (x ∈ A ∪ T)) +
      2 * ((∑ x ∈ A, G.degree x) + ∑ x ∈ T, G.degree x) =
      2 * G.edgeFinset.card + 4 * ∑ x ∈ T, (mask G A x).card := by
  classical
  let S := A ∪ T
  let c (x : V) := decide (x ∈ S)
  let w (x : V) := if x ∈ S then 1 else 0
  have point (x y : V) : mono G c x y + w x * arc G x y + w y * arc G y x =
      arc G x y + 2 * (w x * (w y * arc G x y)) := by
    by_cases a : G.Adj x y <;> by_cases b : x ∈ S <;> by_cases d : y ∈ S <;>
      simp [mono,c,w,arc,a,b,d,G.adj_comm y x]
  have row (x : V) : (∑ y ∈ S, arc G x y) = (mask G S x).card := by
    simp [arc,mask,show S.filter (G.Adj x) = G.neighborFinset x ∩ S by ext; simp [and_comm]]
  have count (x : V) (side other : Finset V) (mem : x ∈ side) (ind : Independent G side)
      (union : S = side ∪ other) : mask G S x = mask G other x := by
    ext y
    have no (hy : y ∈ G.neighborFinset x) : y ∉ side := fun h =>
      ind x mem y h ((G.mem_neighborFinset _ _).mp hy)
    by_cases hy : y ∈ G.neighborFinset x <;> simp [mask,union,hy,no]
  have internal : (∑ x, ∑ y, w x * (w y * arc G x y)) = 2 * ∑ x ∈ T, (mask G A x).card := by
    simp_rw [← mul_sum]
    simp only [w,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]
    simp_rw [row]
    change (∑ x ∈ A ∪ T, (mask G S x).card) = _
    rw [sum_union dis,sum_congr rfl (fun x hx => congrArg Finset.card (count x A T hx ia rfl)),
      sum_congr rfl (fun x hx => congrArg Finset.card (count x T A hx it (union_comm _ _))),
      internal_sum]
    omega
  have forward : (∑ x, ∑ y, w x * arc G x y) = ∑ x ∈ S, G.degree x := by
    simp_rw [← mul_sum,arc_sum]; simp [w,ite_mul]
  have back : (∑ x, ∑ y, w y * arc G y x) = ∑ x ∈ S, G.degree x := sum_comm.trans forward
  have twice : (∑ x, ∑ y, 2 * (w x * (w y * arc G x y))) =
      2 * (2 * ∑ x ∈ T, (mask G A x).card) := by
    rw [← internal]; simp only [mul_sum]
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => point x y)
  simp only [sum_add_distrib,forward,back,arc_sum,G.sum_degrees_eq_twice_card_edges,
    twice] at total
  change lossOn G univ c + _ = _
  change (∑ x, ∑ y, mono G c x y) + (∑ x ∈ A ∪ T, G.degree x) +
    (∑ x ∈ A ∪ T, G.degree x) = _ at total
  rw [sum_union dis] at total
  unfold lossOn
  omega

/-- At 92 edges a failed cut would force ten of the fourteen degree-eight
vertices to see four degree-nine vertices each, and the other four to see
all eight. -/
private theorem attachment_profile (ht : G.CliqueFree 3) (A : Finset V)
    (ia : Independent G A) (size : A.card = 8) (small : Aᶜ.card = 14)
    (da : ∀ x ∈ A, G.degree x = 9) (db : ∀ x ∈ Aᶜ, G.degree x = 8)
    (mass : G.edgeFinset.card = 92) (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let F := Aᶜ.filter (fun x => (mask G A x).card = 4)
    F.card = 10 ∧ ∀ x ∈ Aᶜ, (mask G A x).card = 4 ∨ (mask G A x).card = 8 := by
  classical
  intro F
  let n (x : V) := (mask G A x).card
  let D := Aᶜ.filter (fun x => n x = 3)
  have sumA : (∑ x ∈ A, G.degree x) = 72 := by rw [sum_congr rfl da]; simp [size]
  have lower (T : Finset V) (sub : T ⊆ Aᶜ) (it : Independent G T) :
      T.card * 16 ≤ 5 + 4 * ∑ x ∈ T, n x := by
    have dis : Disjoint A T := disjoint_left.mpr fun x ha ht' => (mem_compl.mp (sub ht')) ha
    have tr := transfer G A T dis ia it
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ A ∪ T)) := by
      by_contra! h; exact bad ⟨_,h⟩
    rw [mass,sumA,sum_congr rfl (fun x hx => db x (sub hx))] at tr
    simp only [sum_const,Nat.nsmul_eq_mul] at tr
    change _ ≤ 5 + 4 * ∑ x ∈ T, (mask G A x).card
    omega
  have three (x) (hx : x ∈ Aᶜ) : 3 ≤ n x := by
    have e := lower {x} (singleton_subset_iff.mpr hx)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    simp only [card_singleton,one_mul,sum_singleton] at e
    omega
  have atMost : D.card ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp big
    have adjacent (u) (hu : u ∈ D) (v) (hv : v ∈ D) (ne : u ≠ v) : G.Adj u v := by
      by_contra notAdj
      have ns : ∀ a ∈ ({u,v} : Finset V), a ∈ Aᶜ := by
        intro a ha; rcases mem_insert.mp ha with rfl | b
        · exact (mem_filter.mp hu).1
        · simpa only [mem_singleton.mp b] using (mem_filter.mp hv).1
      have ind : Independent G {u,v} := by
        intro a ha b hb
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        all_goals first | exact G.loopless.irrefl _ | exact notAdj | exact fun e => notAdj e.symm
      have e := lower {u,v} (fun _ h => ns _ h) ind
      simp [ne,(mem_filter.mp hu).2,(mem_filter.mp hv).2] at e
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨adjacent _ hx _ hy xy,adjacent _ hx _ hz xz,adjacent _ hy _ hz yz⟩)
  have rest (x) (hx : x ∈ Aᶜ) : (G.neighborFinset x \ A).card + n x = 8 := by
    simp [n,mask,db x hx]
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 8 := by
    have s : mask G A x ∪ mask G A y ⊆ A := union_subset inter_subset_right inter_subset_right
    have k := card_le_card s
    rwa [card_union_of_disjoint (mask_disjoint G ht A xy),size] at k
  have possibilities (x) (hx : x ∈ Aᶜ) : n x = 3 ∨ n x = 4 ∨ n x = 8 := by
    have lo := three x hx
    have r := rest x hx
    by_contra! h
    have hi : 5 ≤ n x := by omega
    have sub : G.neighborFinset x \ A ⊆ D := by
      intro y hy
      have yn := mem_compl.mpr (mem_sdiff.mp hy).2
      have p := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1)
      have yl := three y yn
      exact mem_filter.mpr ⟨yn,by omega⟩
    have bd := (card_le_card sub).trans atMost
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x \ A).card by omega)
    have p := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1)
    have ylo := three y (mem_compl.mpr (mem_sdiff.mp hy).2)
    omega
  have total : (∑ x ∈ Aᶜ, n x) = 72 := by
    rw [show (∑ x ∈ Aᶜ, n x) = ∑ x ∈ A, (mask G Aᶜ x).card from internal_sum G Aᶜ A]
    rw [← sumA]
    apply sum_congr rfl
    intro x hx
    have sub : G.neighborFinset x ⊆ Aᶜ := fun y hy => mem_compl.mpr fun ha =>
      ia x hx y ha ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  have each (x) (hx : x ∈ Aᶜ) : n x + (if n x = 3 then 5 else 0) +
      (if n x = 4 then 4 else 0) = 8 := by
    rcases possibilities x hx with e|e|e <;> simp [e]
  have counts := sum_congr rfl each
  simp only [sum_add_distrib,total,sum_ite,sum_const,
    Nat.nsmul_eq_mul,small] at counts
  change 72 + D.card * 5 + F.card * 4 = 14 * 8 at counts
  have zero : D.card = 0 := by omega
  refine ⟨by omega,?_⟩
  intro x hx
  exact (possibilities x hx).resolve_left fun h =>
    (notMem_empty x) (card_eq_zero.mp zero ▸ (show x ∈ D from mem_filter.mpr ⟨hx,h⟩))

/-- Ten vertices have four-element neighbor sets in A. An edge between
two of them pairs complementary sets. A class of five gives a cut directly.
If every class is smaller, two complementary classes use eight vertices,
and the remaining two cannot realize their required internal degrees. -/
private theorem complementary_classes (ht : G.CliqueFree 3) (A : Finset V)
    (ia : Independent G A) (size : A.card = 8) (da : ∀ x ∈ A, G.degree x = 9)
    (db : ∀ x ∈ Aᶜ, G.degree x ≤ 8) (m D : ℕ) (massEq : G.edgeFinset.card = m)
    (slackEq : (∑ x ∈ Aᶜ, (8 - G.degree x)) = D) (smallSlack : D ≤ 2)
    (price : m + D ≤ 93)
    (ten : (Aᶜ.filter (fun x => (mask G A x).card = 4)).card = 10)
    (profile : ∀ x ∈ Aᶜ, (mask G A x).card = 4 ∨ (mask G A x).card = 8) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let M := mask G A
  let F := Aᶜ.filter (fun x => (M x).card = 4)
  let fiber (P : Finset V) := F.filter (fun x => M x = P)
  change F.card = 10 at ten
  have sub (x) : M x ⊆ A := inter_subset_right
  have budget (S : Finset V) (hS : S ⊆ Aᶜ) : (∑ x ∈ S, (8 - G.degree x)) ≤ D := by
    rw [← slackEq]
    exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
  have regular (S : Finset V) (hS : S ⊆ Aᶜ) (big : 3 ≤ S.card) : ∃ x ∈ S, G.degree x = 8 := by
    by_contra! low
    have bound := sum_le_sum (s := S) (f := fun _ => 1) (g := fun x => 8 - G.degree x)
      fun x hx => by have := db x (hS hx); have := low x hx; omega
    have h := budget S hS
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at bound
    omega
  have cap (P : Finset V) (ps : P ⊆ A) (cp : P.card = 4) : (fiber P).card ≤ 4 := by
    let K := A \ P
    have ck : K.card = 4 := by rw [card_sdiff_of_subset ps,size,cp]
    have inside (x) (hx : x ∈ fiber P) : x ∈ Aᶜ := (mem_filter.mp (mem_filter.mp hx).1).1
    have matchP (x) (hx : x ∈ fiber P) : M x = P := (mem_filter.mp hx).2
    have dis : Disjoint K (fiber P) := disjoint_left.mpr fun x h hx =>
      (mem_compl.mp (inside x hx)) (mem_sdiff.mp h).1
    have sep (x) (hx : x ∈ K) (y) (hy : y ∈ fiber P) : ¬ G.Adj x y := by
      intro xy
      have hm : x ∈ M y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(mem_sdiff.mp hx).1⟩
      exact (mem_sdiff.mp hx).2 (matchP y hy ▸ hm)
    obtain ⟨p,hp⟩ := card_pos.mp (show P.card > 0 by omega)
    have ind : Independent G (K ∪ fiber P) := by
      intro x hx y hy xy
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact ia x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 xy
      · exact sep x hx y hy xy
      · exact sep y hy x hx xy.symm
      · have disxy := mask_disjoint G ht A xy
        exact disjoint_left.mp disxy (show p ∈ M x by rw [matchP x hx]; exact hp)
          (show p ∈ M y by rw [matchP y hy]; exact hp)
    have cut := independent_identity G _ ind
    rw [sum_union dis,sum_congr rfl (fun x (hx : x ∈ K) => da x (mem_sdiff.mp hx).1),massEq] at cut
    simp only [sum_const,ck,Nat.nsmul_eq_mul] at cut
    have account := sum_congr (s₁ := fiber P) rfl fun x hx => Nat.sub_add_cancel (db x (inside x hx))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at account
    have slack := budget (fiber P) (fun x hx => inside x hx)
    by_contra! big
    exact bad ⟨fun x => decide (x ∈ K ∪ fiber P),by omega⟩
  have inclusion (x) (hx : x ∈ F) : G.neighborFinset x \ A ⊆ fiber (A \ M x) := by
      have cx := (mem_filter.mp hx).2
      intro y hy
      obtain ⟨ng,ha⟩ := mem_sdiff.mp hy
      have xy := (G.mem_neighborFinset _ _).mp ng
      have d := mask_disjoint G ht A xy
      have ys : M y ⊆ A \ M x := fun z hz =>
        mem_sdiff.mpr ⟨sub y hz,fun h => disjoint_left.mp d h hz⟩
      have four : (A \ M x).card = 4 := by rw [card_sdiff_of_subset (sub x),size,cx]
      have bound := card_le_card ys
      have opts := profile y (mem_compl.mpr ha)
      change (M y).card = 4 ∨ (M y).card = 8 at opts
      have cy : (M y).card = 4 := by omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr ha,cy⟩,
        eq_of_subset_of_card_le ys (by omega)⟩
  have separate {P Q : Finset V} (ne : P ≠ Q) : Disjoint (fiber P) (fiber Q) :=
    disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  let R (x : V) := G.neighborFinset x \ A
  have rc (x) (hx : x ∈ F) : (R x).card + 4 = G.degree x := by
    have a := card_sdiff_add_card_inter (G.neighborFinset x) A
    change (R x).card + (M x).card = _ at a
    rwa [(mem_filter.mp hx).2,G.card_neighborFinset_eq_degree] at a
  obtain ⟨x,hx,dx⟩ := regular F (filter_subset _ _) (by omega)
  have rx := rc x hx
  obtain ⟨y,hy,dy⟩ := regular (R x) (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) (by omega)
  obtain ⟨yf,ey⟩ := mem_filter.mp (inclusion x hx hy)
  change M y = A \ M x at ey
  have inv : A \ M y = M x := by rw [ey,Finset.sdiff_sdiff_eq_self (sub x)]
  have fourY : (fiber (M y)).card = 4 := by
    have h := card_le_card (inclusion x hx)
    change (R x).card ≤ _ at h
    rw [← ey] at h
    have hi := cap (M y) (sub y) (mem_filter.mp yf).2
    omega
  have fourX : (fiber (M x)).card = 4 := by
    have h := card_le_card (inclusion y yf)
    change (R y).card ≤ _ at h
    rw [inv] at h
    have hi := cap (M x) (sub x) (mem_filter.mp hx).2
    have ry := rc y yf
    omega
  have neq : M x ≠ M y := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (M x).card by rw [(mem_filter.mp hx).2]; decide)
    intro e
    have hpy : p ∈ M y := e ▸ hp
    rw [ey] at hpy
    exact (mem_sdiff.mp hpy).2 hp
  let U := fiber (M x) ∪ fiber (M y)
  have eight : U.card = 8 := by rw [card_union_of_disjoint (separate neq),fourX,fourY]
  have us : U ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have rest := card_sdiff_of_subset us
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (F \ U).card by omega)
  obtain ⟨zf,zu⟩ := mem_sdiff.mp hz
  have zx : M z ≠ M x := fun e => zu (mem_union_left _ (mem_filter.mpr ⟨zf,e⟩))
  have zy : M z ≠ M y := fun e => zu (mem_union_right _ (mem_filter.mpr ⟨zf,e⟩))
  have zs : R z ⊆ (F \ U).erase z := by
    intro w hw
    obtain ⟨wf,ew⟩ := mem_filter.mp (inclusion z zf hw)
    have rev : A \ M w = M z := by rw [ew,Finset.sdiff_sdiff_eq_self (sub z)]
    have zw := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1
    refine mem_erase.mpr ⟨zw.ne.symm,mem_sdiff.mpr ⟨wf,?_⟩⟩
    intro wu
    rcases mem_union.mp wu with a|b
    · rw [(mem_filter.mp a).2,← ey] at rev
      exact zy rev.symm
    · rw [(mem_filter.mp b).2,inv] at rev
      exact zx rev.symm
  have b := card_le_card zs
  rw [card_erase_of_mem hz] at b
  have remZ := rc z zf
  have minZ := single_le_sum (f := fun w => 8 - G.degree w) (fun w _ => Nat.zero_le _)
    (mem_filter.mp zf).1
  rw [slackEq] at minZ
  omega

/-- With eight independent degree-nine vertices and fourteen degree-eight
vertices, the ten four-neighbor masks cannot all avoid a 17-deletion cut.
Every occurring mask and its complement would need exactly four copies. -/
private theorem rule_out_92 (ht : G.CliqueFree 3) (A : Finset V)
    (ia : Independent G A) (size : A.card = 8) (small : Aᶜ.card = 14)
    (da : ∀ x ∈ A, G.degree x = 9) (db : ∀ x ∈ Aᶜ, G.degree x = 8)
    (mass : G.edgeFinset.card = 92) : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  obtain ⟨ten,profile⟩ := attachment_profile G ht A ia size small da db mass bad
  have slack : (∑ x ∈ Aᶜ, (8 - G.degree x)) = 0 :=
    sum_eq_zero fun x hx => by rw [db x hx]; decide
  exact bad (complementary_classes G ht A ia size da (fun x hx => (db x hx).le) 92 0 mass slack
    (by decide) (by decide) ten profile)

/-- The full 92-and-above range when all degrees are at most nine. -/
theorem degree_nine_from_92 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (edges : 92 ≤ G.edgeFinset.card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  obtain ⟨ind,_,lim,exactCase⟩ := obstruction_profile G ht order cap bad
  have eq : G.edgeFinset.card = 92 := by omega
  obtain ⟨size,db⟩ := exactCase eq
  change A.card = 8 at size
  exact bad (rule_out_92 G ht A ind size (by rw [card_compl,order,size])
    (fun _ h => (mem_filter.mp h).2) db eq)

private theorem deficit_identity (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) :
    let A := univ.filter (fun x => G.degree x = 9)
    (∑ x ∈ Aᶜ, (8 - G.degree x)) + 2 * G.edgeFinset.card = 176 + A.card := by
  classical
  intro A
  have bound : A.card ≤ 22 := (card_le_univ A).trans_eq order
  have low (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have bound := cap x
    have ne : G.degree x ≠ 9 := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  have nine (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have split := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_congr rfl nine,G.sum_degrees_eq_twice_card_edges] at split
  have slack := sum_congr (s₁ := Aᶜ) rfl (fun x hx => Nat.sub_add_cancel (low x hx))
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_compl,order] at split slack
  omega

/-- At the next edge count the deficit of the lower-degree vertices relative
to degree eight is exactly the number of degree-nine vertices minus six. -/
theorem frontier_91 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    6 ≤ A.card ∧ A.card ≤ 8 ∧ (∑ x ∈ Aᶜ, (8 - G.degree x)) + 6 = A.card := by
  classical
  intro A
  have up := (obstruction_profile G ht order cap bad).2.1
  change A.card ≤ 8 at up
  have h := deficit_identity G order cap
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 2 * G.edgeFinset.card = 176 + A.card at h
  omega

/-- For eight high vertices at 91 edges, moving one lower-degree vertex
across the cut controls its attachment size. Rounding each size up to four
or eight costs at most two in total. Both sums are multiples of four. -/
private theorem masks_eight_91 (ht : G.CliqueFree 3) (A : Finset V)
    (ia : Independent G A) (size : A.card = 8) (small : Aᶜ.card = 14)
    (da : ∀ x ∈ A, G.degree x = 9) (db : ∀ x ∈ Aᶜ, G.degree x ≤ 8)
    (deficit : (∑ x ∈ Aᶜ, (8 - G.degree x)) = 2)
    (mass : G.edgeFinset.card = 91) (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let F := Aᶜ.filter (fun x => (mask G A x).card = 4)
    F.card = 10 ∧ ∀ x ∈ Aᶜ, (mask G A x).card = 4 ∨ (mask G A x).card = 8 := by
  classical
  intro F
  let n (x : V) := (mask G A x).card
  have sumA : (∑ x ∈ A, G.degree x) = 72 := by rw [sum_congr rfl da]; simp [size]
  have total : (∑ x ∈ Aᶜ, n x) = 72 := by
    rw [show (∑ x ∈ Aᶜ, n x) = ∑ x ∈ A, (mask G Aᶜ x).card from internal_sum G Aᶜ A,← sumA]
    apply sum_congr rfl
    intro x hx
    have sub : G.neighborFinset x ⊆ Aᶜ := fun y hy => mem_compl.mpr fun h =>
      ia x hx y h ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  have localBound (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 2 * n x + 1 := by
    have dis : Disjoint A {x} := disjoint_singleton_right.mpr (mem_compl.mp hx)
    have ind : Independent G {x} := fun y hy z hz => by
      simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x
    have h := transfer G A {x} dis ia ind
    have fail : 34 < lossOn G univ (fun z => decide (z ∈ A ∪ {x})) := by
      by_contra! win; exact bad ⟨_,win⟩
    rw [sumA,mass,sum_singleton,sum_singleton] at h
    change G.degree x ≤ 2 * (mask G A x).card + 1
    omega
  have minDegree (x) (hx : x ∈ Aᶜ) : 6 ≤ G.degree x := by
    have h := single_le_sum (f := fun y => 8 - G.degree y) (fun y _ => Nat.zero_le _) hx
    omega
  have minMask (x) (hx : x ∈ Aᶜ) : 3 ≤ n x := by
    have := localBound x hx; have := minDegree x hx; omega
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 8 := by
    have s : mask G A x ∪ mask G A y ⊆ A := union_subset inter_subset_right inter_subset_right
    have k := card_le_card s
    rwa [card_union_of_disjoint (mask_disjoint G ht A xy),size] at k
  have pure (x) (hx : x ∈ Aᶜ) (five : 5 ≤ n x) : G.degree x = n x := by
    let B := G.neighborFinset x \ A
    have rest : B.card + n x = G.degree x := by
      simpa only [B,n,mask,G.card_neighborFinset_eq_degree] using card_sdiff_add_card_inter (G.neighborFinset x) A
    by_contra impure
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
    have smallNeighbor (z) (hz : z ∈ B) : n z = 3 ∧ n x = 5 := by
      have a := minMask z (mem_compl.mpr (mem_sdiff.mp hz).2)
      have b := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1)
      omega
    have used : B.card ≤ ∑ z ∈ B, (8 - G.degree z) := by
      have k := sum_le_sum (s := B) (f := fun _ => 1) (g := fun z => 8 - G.degree z) fun z hz => by
        have eq := (smallNeighbor z hz).1
        have b := localBound z (mem_compl.mpr (mem_sdiff.mp hz).2)
        omega
      simpa using k
    have fresh : x ∉ B := fun h => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
    have sub : insert x B ⊆ Aᶜ := by
      intro z hz; rcases mem_insert.mp hz with rfl|h
      · exact hx
      · exact mem_compl.mpr (mem_sdiff.mp h).2
    have bound := sum_le_sum_of_subset_of_nonneg (f := fun z => 8 - G.degree z) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert fresh,deficit] at bound
    have eq := (smallNeighbor y hy).2
    omega
  let r (x : V) := if n x ≤ 4 then 4 else 8
  have range (x) (hx : x ∈ Aᶜ) : n x ≤ r x ∧ r x ≤ n x + (8 - G.degree x) := by
    have d := db x hx
    have lo := minMask x hx
    have b := localBound x hx
    unfold r
    split
    · omega
    · have e := pure x hx (by omega); omega
  have bot := sum_le_sum (s := Aᶜ) fun x hx => (range x hx).1
  have top := sum_le_sum (s := Aᶜ) fun x hx => (range x hx).2
  rw [sum_add_distrib,total,deficit] at top
  rw [total] at bot
  let L := Aᶜ.filter fun x => n x ≤ 4
  have cost : (∑ x ∈ Aᶜ, r x) + 4 * L.card = 112 := by
    have e := sum_congr (s₁ := Aᶜ) rfl (fun x _ => show r x + (if n x ≤ 4 then 4 else 0) = 8 by
      unfold r; split <;> rfl)
    simpa only [sum_add_distrib,sum_ite,sum_const,small,Nat.nsmul_eq_mul,mul_zero,add_zero,Nat.mul_comm 4] using e
  have sharp (x) (hx : x ∈ Aᶜ) : n x = r x := by
    by_contra ne
    have h := sum_lt_sum (fun y hy => (range y hy).1) ⟨x,hx,lt_of_le_of_ne (range x hx).1 ne⟩
    rw [total] at h
    omega
  have opts (x) (hx : x ∈ Aᶜ) : n x = 4 ∨ n x = 8 := by
    rw [sharp x hx]
    unfold r
    split <;> simp
  have same : F = L := by
    ext x
    change (x ∈ Aᶜ.filter (fun y => n y = 4)) ↔ x ∈ Aᶜ.filter (fun y => n y ≤ 4)
    simp only [mem_filter]
    constructor
    · rintro ⟨h,e⟩; exact ⟨h,e.le⟩
    · rintro ⟨h,e⟩; exact ⟨h,(opts x h).resolve_right (by omega)⟩
  exact ⟨by rw [same]; omega,opts⟩

/-- At 91 edges, eight or more degree-nine vertices suffice. -/
theorem eight_nines_91 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 91)
    (eight : 8 ≤ (univ.filter (fun x => G.degree x = 9)).card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  have ind := (obstruction_profile G ht order cap bad).1
  obtain ⟨_,hi,total⟩ := frontier_91 G ht order cap mass bad
  change A.card ≤ 8 at hi
  change 8 ≤ A.card at eight
  have size : A.card = 8 := by omega
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 6 = A.card at total
  have slack : (∑ x ∈ Aᶜ, (8 - G.degree x)) = 2 := by omega
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have db (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have b := cap x
    have no : G.degree x ≠ 9 := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  obtain ⟨ten,profile⟩ := masks_eight_91 G ht A ind size (by rw [card_compl,order,size])
    da db slack mass bad
  exact bad (complementary_classes G ht A ind size da db 91 2 mass slack (by decide) (by decide) ten profile)

private theorem equal_of_neighbor_subset
    (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {x a : V} (sub : G.neighborFinset x ⊆ G.neighborFinset a) :
    G.neighborFinset x = G.neighborFinset a := by
  classical
  apply Subset.antisymm sub
  intro y hy
  by_contra no
  have ne : x ≠ y := by
    rintro rfl
    have ax := (G.mem_neighborFinset _ _).mp hy
    exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp (sub ((G.mem_neighborFinset _ _).mpr ax.symm)))
  obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne
    (fun e => no ((G.mem_neighborFinset _ _).mpr e))
  have one : s.card = 1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have xv : G.Adj x v := ci.1 (by simp) (by simp) (by simpa using hi)
  have yv : G.Adj y v := cj.1 (by simp) (by simp) (by simpa using hj)
  exact neighbor_independent G sat.prop a y v hy (sub ((G.mem_neighborFinset _ _).mpr xv)) yv

private theorem root_switch_91 (S T : Finset V) (ind : Independent G S) (it : Independent G T)
    (outside : T ⊆ Sᶜ) (scores : (∑ x ∈ S, G.degree x) = 72) (mass : G.edgeFinset.card ≤ 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    2 * (∑ x ∈ T, G.degree x) ≤ 3 + 4 * (∑ x ∈ T, (mask G S x).card) := by
  classical
  have dis : Disjoint S T := disjoint_left.mpr fun x hx hy => (mem_compl.mp (outside hy)) hx
  have eq := transfer G S T dis ind it
  have fails : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ T)) := by
    by_contra! yes; exact bad ⟨_,yes⟩
  rw [scores] at eq
  omega

/-- If all nine neighbors have degree eight and the whole graph has
minimum degree eight, the root belongs to a twin class of size three or
four. Other vertices outside its neighborhood meet it in four or five
vertices. Saturation is needed to turn containment into equality. -/
private theorem root_twins_91 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (minD : ∀ x, 8 ≤ G.degree x) (mass : G.edgeFinset.card ≤ 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) (a : V) (d : G.degree a = 9)
    (low : ∀ x ∈ G.neighborFinset a, G.degree x = 8) :
    let S := G.neighborFinset a
    let C := Sᶜ.filter (fun x => G.neighborFinset x = S)
    (3 ≤ C.card ∧ C.card ≤ 4) ∧
      ∀ x ∈ Sᶜ, 4 ≤ (mask G S x).card ∧ (G.neighborFinset x ≠ S → (mask G S x).card ≤ 5) := by
  classical
  intro S C
  let n (x : V) := (mask G S x).card
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans d
  have thirteen : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have scores : (∑ x ∈ S, G.degree x) = 72 := by rw [sum_congr rfl low]; simp [d]
  have total : (∑ x ∈ Sᶜ, n x) = 72 := by
    rw [show (∑ x ∈ Sᶜ, n x) = ∑ x ∈ S, (mask G Sᶜ x).card from internal_sum G Sᶜ S,← scores]
    apply sum_congr rfl
    intro x hx
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun h =>
      ind x hx y h ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  have lower (x) (hx : x ∈ Sᶜ) : 4 ≤ n x := by
    have it : Independent G {x} := fun y hy z hz => by
      simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x
    have h := root_switch_91 G S {x} ind it (singleton_subset_iff.mpr hx) scores mass bad
    simp only [sum_singleton] at h
    have deg := minD x
    change 4 ≤ (mask G S x).card
    omega
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have sub : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at h
  have high (x) (different : G.neighborFinset x ≠ S) : n x ≤ 5 := by
    have no : ¬ G.neighborFinset x ⊆ S := fun sub => different (equal_of_neighbor_subset G sat sub)
    obtain ⟨y,hy,yout⟩ := not_subset.mp no
    have h := pair ((G.mem_neighborFinset _ _).mp hy)
    have l := lower y (mem_compl.mpr yout)
    omega
  let F := Sᶜ.filter fun x => n x = 4
  have account (x) (hx : x ∈ Sᶜ) : n x + (if n x = 4 then 1 else 0) =
      5 + (if G.neighborFinset x = S then 4 else 0) := by
    by_cases same : G.neighborFinset x = S
    · have nn : n x = 9 := by simp [n,mask,same,nine]
      simp [nn,same]
    · have l := lower x hx; have u := high x same
      rcases (show n x = 4 ∨ n x = 5 by omega) with e|e <;> simp [same,e]
  have e := sum_congr rfl account
  simp only [sum_add_distrib,total,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    mul_zero,add_zero,thirteen] at e
  change 72 + F.card = 13 * 5 + C.card * 4 at e
  have dis : Disjoint F C := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    have eq := (mem_filter.mp hx).2
    have same := (mem_filter.mp h).2
    have nn : n x = 9 := by simp [n,mask,same,nine]
    omega
  have num := card_le_card (show F ∪ C ⊆ Sᶜ from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis,thirteen] at num
  have three : 3 ≤ C.card := by
    by_contra! few
    have remaining := card_sdiff_of_subset (show F ∪ C ⊆ Sᶜ from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis,thirteen] at remaining
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Sᶜ \ (F ∪ C)).card by omega)
    obtain ⟨out,hout⟩ := mem_sdiff.mp hx
    have different : G.neighborFinset x ≠ S := fun h => hout (mem_union_right _ (mem_filter.mpr ⟨out,h⟩))
    have nf : n x ≠ 4 := fun h => hout (mem_union_left _ (mem_filter.mpr ⟨out,h⟩))
    have nx : n x = 5 := by have := lower x out; have := high x different; omega
    have sub : G.neighborFinset x \ S ⊆ F := by
      intro y hy
      obtain ⟨ng,ns⟩ := mem_sdiff.mp hy
      have h := pair ((G.mem_neighborFinset _ _).mp ng)
      have l := lower y (mem_compl.mpr ns)
      exact mem_filter.mpr ⟨mem_compl.mpr ns,by omega⟩
    have bd := card_le_card sub
    have r := card_sdiff_add_card_inter (G.neighborFinset x) S
    change (G.neighborFinset x \ S).card + n x = _ at r
    rw [G.card_neighborFinset_eq_degree] at r
    have m := minD x
    omega
  exact ⟨⟨three,by omega⟩,fun x hx => ⟨lower x hx,high x⟩⟩

/-- Six degree-nine vertices at mass 91 would form two triples of twins.
Their two neighborhoods overlap in five vertices. The three vertices outside
both neighborhoods cannot accommodate all the required edges. -/
theorem six_nines_91 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 91)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 6 at six
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have slack := (frontier_91 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 6 = A.card at slack
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have db (x) (hx : x ∈ Aᶜ) : G.degree x = 8 := by
    have h := single_le_sum (f := fun y => 8 - G.degree y) (fun y _ => Nat.zero_le _) hx
    have ne : G.degree x ≠ 9 := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have c := cap x
    omega
  have minD (x) : 8 ≤ G.degree x := by
    by_cases h : x ∈ A
    · rw [da x h]; decide
    · rw [db x (mem_compl.mpr h)]
  have low {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia a ha x ax ((G.mem_neighborFinset _ _).mp hx)
  let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
  have classes {a} (ha : a ∈ A) : (3 ≤ (twins a).card ∧ (twins a).card ≤ 4) ∧
      ∀ x ∉ G.neighborFinset a, 4 ≤ (mask G (G.neighborFinset a) x).card ∧
        (G.neighborFinset x ≠ G.neighborFinset a → (mask G (G.neighborFinset a) x).card ≤ 5) := by
    have h := root_twins_91 G sat order minD mass.le bad a (da a ha) (fun x hx => db x (low ha hx))
    have same : (G.neighborFinset a)ᶜ.filter (fun x => G.neighborFinset x = G.neighborFinset a) = twins a := by
      ext x
      simp only [twins,mem_filter,mem_compl]
      constructor
      · rintro ⟨_,e⟩
        have dx : G.degree x = 9 := by
          simpa only [G.card_neighborFinset_eq_degree,da a ha] using congrArg Finset.card e
        exact ⟨mem_filter.mpr ⟨mem_univ _,dx⟩,e⟩
      · rintro ⟨hx,e⟩
        exact ⟨fun n => (mem_compl.mp (low ha n)) hx,e⟩
    exact ⟨same ▸ h.1,fun x hx => h.2 x (mem_compl.mpr hx)⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have ca := (classes ha).1
  have ra := card_sdiff_of_subset (show twins a ⊆ A from filter_subset _ _)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A \ twins a).card by omega)
  obtain ⟨ba,bt⟩ := mem_sdiff.mp hb
  have cb := (classes ba).1
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have diff : T ≠ S := fun e => bt (mem_filter.mpr ⟨ba,e⟩)
  have dt : Disjoint (twins a) (twins b) := Finset.disjoint_left.mpr fun x hx hy =>
    diff ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have all : twins a ∪ twins b = A := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dt]; omega
  have nineS : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans (da a ha)
  have nineT : T.card = 9 := (G.card_neighborFinset_eq_degree b).trans (da b ba)
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have outside (x) (hx : x ∈ A) : x ∉ S := fun e => (mem_compl.mp (low ha e)) hx
  have score : (∑ x ∈ S, G.degree x) = 72 := by
    rw [sum_congr rfl (fun x (hx : x ∈ S) => db x (low ha hx))]
    simp only [sum_const,nineS,Nat.nsmul_eq_mul]
  have upper := ((classes ha).2 b (outside b ba)).2 diff
  change (T ∩ S).card ≤ 5 at upper
  obtain ⟨i,j,ih,jh,ij⟩ := one_lt_card_iff.mp (show 1 < (twins b).card by omega)
  have subsetB : ({i,j} : Finset V) ⊆ twins b := insert_subset ih (singleton_subset_iff.mpr jh)
  have subsetA : ({i,j} : Finset V) ⊆ A := subsetB.trans (filter_subset _ _)
  have independentPair : Independent G {i,j} := fun x hx y hy => ia x (subsetA hx) y (subsetA hy)
  have overlap := root_switch_91 G S {i,j} indS independentPair
    (fun x hx => mem_compl.mpr (outside x (subsetA hx))) score mass.le bad
  have sumP (v) (hv : v ∈ twins b) : (mask G S v).card = (T ∩ S).card := by
    rw [mask,(mem_filter.mp hv).2]
  simp only [sum_pair ij,da i (mem_filter.mp ih).1,da j (mem_filter.mp jh).1,
    sumP i ih,sumP j jh] at overlap
  have five : (S ∩ T).card = 5 := by rw [inter_comm]; omega
  let U := Aᶜ \ (S ∪ T)
  have sixteen : Aᶜ.card = 16 := by rw [card_compl,order,six]
  have both : S ∪ T ⊆ Aᶜ := union_subset (low ha) (low ba)
  have three : U.card = 3 := by
    have h := card_union_add_card_inter S T
    have z := card_sdiff_of_subset both
    change U.card = _ at z
    omega
  have noHigh {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ := by
    intro x adj
    refine mem_compl.mpr fun ax => (mem_sdiff.mp hu).2 ?_
    rw [← all] at ax
    have xu : u ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
    rcases mem_union.mp ax with h|h
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_left _ xu
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_right _ xu
  have notInd : ¬ Independent G U := by
    intro iu
    have ind : Independent G (A ∪ U) := by
      intro x hx y hy edge
      rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
      · exact ia x h y k edge
      · exact mem_compl.mp (noHigh k ((G.mem_neighborFinset _ _).mpr edge.symm)) h
      · exact mem_compl.mp (noHigh h ((G.mem_neighborFinset _ _).mpr edge)) k
      · exact iu x h y k edge
    have cut := independent_identity G _ ind
    have ds : Disjoint A U := Finset.disjoint_left.mpr fun x hx hy => (mem_compl.mp (mem_sdiff.mp hy).1) hx
    rw [sum_union ds,sum_congr rfl da,sum_congr rfl (fun x (hx : x ∈ U) => db x (mem_sdiff.mp hx).1),mass] at cut
    simp only [sum_const,six,three,Nat.nsmul_eq_mul] at cut
    exact bad ⟨fun x => decide (x ∈ A ∪ U),by omega⟩
  have middle : ∃ m ∈ U, 2 ≤ (mask G U m).card := by
    unfold Independent at notInd
    push Not at notInd
    obtain ⟨u,hu,v,hv,uv⟩ := notInd
    have dis := mask_disjoint G sat.prop univ uv
    simp only [mask,inter_univ] at dis
    have cover : G.neighborFinset u ∪ G.neighborFinset v = Aᶜ := by
      apply eq_of_subset_of_card_le (union_subset (noHigh hu) (noHigh hv))
      rw [card_union_of_disjoint dis,sixteen,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,
        db u (mem_sdiff.mp hu).1,db v (mem_sdiff.mp hv).1]
    have e : mask G U u ∪ mask G U v = U := by
      unfold mask
      rw [← union_inter_distrib_right,cover,inter_eq_right.mpr sdiff_subset]
    have k := congrArg Finset.card e
    rw [card_union_of_disjoint (mask_disjoint G sat.prop U uv),three] at k
    by_cases lo : 2 ≤ (mask G U u).card
    · exact ⟨u,hu,lo⟩
    · exact ⟨v,hv,by omega⟩
  obtain ⟨m,hm,dm⟩ := middle
  have avoids (f) (hf : f ∈ S ∩ T) : ¬ G.Adj m f := by
    intro mf
    have allA : A ⊆ G.neighborFinset f := by
      intro x hx
      rw [← all] at hx
      apply (G.mem_neighborFinset _ _).mpr
      apply SimpleGraph.Adj.symm
      apply (G.mem_neighborFinset _ _).mp
      rcases mem_union.mp hx with h|h
      · rw [(mem_filter.mp h).2]; exact (mem_inter.mp hf).1
      · rw [(mem_filter.mp h).2]; exact (mem_inter.mp hf).2
    have neighbors : G.neighborFinset f \ A ⊆ U := by
      intro w hw
      obtain ⟨ng,wa⟩ := mem_sdiff.mp hw
      have edge := (G.mem_neighborFinset _ _).mp ng
      exact mem_sdiff.mpr ⟨mem_compl.mpr wa,fun k => (mem_union.mp k).elim
        (fun ws => indS f (mem_inter.mp hf).1 w ws edge)
        (fun wt => indT f (mem_inter.mp hf).2 w wt edge)⟩
    have neq := card_sdiff_of_subset allA
    rw [G.card_neighborFinset_eq_degree,db f (low ha (mem_inter.mp hf).1),six] at neq
    have sub : G.neighborFinset f \ A ⊆ mask G U f := fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,neighbors h⟩
    have cardF := card_le_card sub
    have bound := card_le_card (show mask G U m ∪ mask G U f ⊆ U from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop U mf),three] at bound
    omega
  have ms : m ∉ S := fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)
  have mt : m ∉ T := fun h => (mem_sdiff.mp hm).2 (mem_union_right _ h)
  have s4 := ((classes ha).2 m ms).1
  have t4 := ((classes ba).2 m mt).1
  have sep : Disjoint (mask G S m) (mask G T m) := Finset.disjoint_left.mpr fun f h k =>
    avoids f (mem_inter.mpr ⟨(mem_inter.mp h).2,(mem_inter.mp k).2⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have sepU : Disjoint (mask G S m ∪ mask G T m) (mask G U m) := by
    apply Finset.disjoint_left.mpr
    intro f h k
    exact (mem_sdiff.mp (mem_inter.mp k).2).2 ((mem_union.mp h).elim
      (fun z => mem_union_left _ (mem_inter.mp z).2) (fun z => mem_union_right _ (mem_inter.mp z).2))
  have bound := card_le_card (show (mask G S m ∪ mask G T m) ∪ mask G U m ⊆ G.neighborFinset m from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  rw [card_union_of_disjoint sepU,card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,db m (mem_sdiff.mp hm).1] at bound
  change 4 ≤ (mask G S m).card at s4
  change 4 ≤ (mask G T m).card at t4
  omega

/-- The only unresolved degree sequence at 91 edges has seven independent
vertices of degree nine, fourteen of degree eight and one of degree seven. -/
theorem only_seven_91 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    A.card = 7 ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      ∃ w ∈ Aᶜ, G.degree w = 7 ∧ ∀ x ∈ Aᶜ, x ≠ w → G.degree x = 8 := by
  classical
  intro A
  obtain ⟨lo,hi,slack⟩ := frontier_91 G sat.prop order cap mass bad
  change 6 ≤ A.card at lo
  change A.card ≤ 8 at hi
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 6 = A.card at slack
  have n6 : A.card ≠ 6 := fun e => bad (six_nines_91 G sat order cap mass e)
  have n8 : ¬ 8 ≤ A.card := fun e => bad (eight_nines_91 G sat.prop order cap mass e)
  have seven : A.card = 7 := by omega
  have low (x) (hx : x ∈ Aᶜ) : G.degree x = 7 ∨ G.degree x = 8 := by
    have bound := cap x
    have ne : G.degree x ≠ 9 := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have d := single_le_sum (f := fun y => 8 - G.degree y) (fun _ _ => Nat.zero_le _) hx
    omega
  have each (x) (hx : x ∈ Aᶜ) : 8 - G.degree x = if G.degree x = 7 then 1 else 0 := by
    rcases low x hx with e|e <;> simp [e]
  have count := sum_congr rfl each
  simp only [sum_boole,Nat.cast_id] at count
  have one : (Aᶜ.filter fun x => G.degree x = 7).card = 1 := by omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have wmem : w ∈ Aᶜ.filter (fun x => G.degree x = 7) := hw ▸ mem_singleton_self w
  refine ⟨seven,(obstruction_profile G sat.prop order cap bad).1,w,(mem_filter.mp wmem).1,
    (mem_filter.mp wmem).2,?_⟩
  intro x hx different
  apply (low x hx).resolve_left
  intro e
  have h : x ∈ Aᶜ.filter (fun y => G.degree y = 7) := mem_filter.mpr ⟨hx,e⟩
  rw [hw,mem_singleton] at h
  exact different h

/-- A high vertex has at least three twins counting itself even when its
neighborhood may contain the unique degree-seven vertex. -/
private theorem exceptional_root (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card ≤ 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) (e a : V)
    (de : G.degree e = 7) (regular : ∀ x, x ≠ e → 8 ≤ G.degree x)
    (da : G.degree a = 9) (near : ∀ x ∈ G.neighborFinset a, x ≠ e → G.degree x = 8) :
    let S := G.neighborFinset a
    let C := Sᶜ.filter fun x => G.neighborFinset x = S
    3 ≤ C.card ∧ C.card ≤ 4 ∧ ∀ x ∈ Sᶜ, G.neighborFinset x ≠ S → (mask G S x).card ≤ 5 := by
  classical
  intro S C
  let n (x : V) := (mask G S x).card
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans da
  have thirteen : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have minD (x) : 7 ≤ G.degree x := by
    by_cases h : x = e
    · rw [h,de]
    · have := regular x h; omega
  let w := ∑ x ∈ S, G.degree x
  have clean (h : e ∉ S) : w = 72 := by
    unfold w
    rw [sum_congr rfl (fun x hx => near x hx (fun eq => h (eq ▸ hx)))]
    simp [da]
  have score : 71 ≤ w ∧ w ≤ 72 := by
    by_cases h : e ∈ S
    · have b : ∀ x ∈ S.erase e, G.degree x = 8 := fun x hx =>
        near x (mem_erase.mp hx).2 (mem_erase.mp hx).1
      have k := sum_erase_add S (fun x => G.degree x) h
      rw [sum_congr rfl b,de,sum_const,card_erase_of_mem h,nine] at k
      change (9 - 1) * 8 + 7 = w at k
      omega
    · rw [clean h]; decide
  have total : (∑ x ∈ Sᶜ, n x) = w := by
    rw [show (∑ x ∈ Sᶜ, n x) = ∑ x ∈ S, (mask G Sᶜ x).card from internal_sum G Sᶜ S]
    apply sum_congr rfl
    intro x hx
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun h =>
      ind x hx y h ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  have sw (T : Finset V) (sub : T ⊆ Sᶜ) (it : Independent G T) :
      2 * (w + ∑ x ∈ T, G.degree x) ≤ 147 + 4 * ∑ x ∈ T, n x := by
    have dis : Disjoint S T := Finset.disjoint_left.mpr fun x hx hy => (mem_compl.mp (sub hy)) hx
    have eq := transfer G S T dis ind it
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ T)) := by by_contra! h; exact bad ⟨_,h⟩
    dsimp only [w,n]
    omega
  have one (x) (hx : x ∈ Sᶜ) : 2 * (w + G.degree x) ≤ 147 + 4*n x := by
    have h := sw {x} (singleton_subset_iff.mpr hx)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    simpa only [sum_singleton] using h
  have lower (x) (hx : x ∈ Sᶜ) : 3 ≤ n x := by have := one x hx; have := minD x; omega
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have sub : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at h
  have smallAdj {x y : V} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) (ne : x ≠ y) (nx : n x = 3)
      (ny : n y = 3) : G.Adj x y := by
    by_contra no
    have sub : ({x,y}:Finset V) ⊆ Sᶜ := insert_subset hx (singleton_subset_iff.mpr hy)
    have it : Independent G {x,y} := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      all_goals first | exact G.loopless.irrefl _ | exact no | exact fun h => no h.symm
    have h := sw {x,y} sub it
    simp only [sum_pair ne,nx,ny] at h
    have a1 := minD x; have a2 := minD y
    by_cases xe : x = e
    · have := regular y (by intro eq; exact ne (xe.trans eq.symm)); omega
    · have := regular x xe; omega
  have high (x) (hx : x ∈ Sᶜ) (dif : G.neighborFinset x ≠ S) : n x ≤ 5 := by
    by_contra! hi
    let R := G.neighborFinset x \ S
    have no : ¬ G.neighborFinset x ⊆ S := fun sub => dif (equal_of_neighbor_subset G sat sub)
    obtain ⟨y,hy,ys⟩ := not_subset.mp no
    have eq (v) (hv : v ∈ R) : n x = 6 ∧ n v = 3 := by
      have p := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1)
      have l := lower v (mem_compl.mpr (mem_sdiff.mp hv).2); omega
    have ry : y ∈ R := mem_sdiff.mpr ⟨hy,ys⟩
    have atMost : R.card ≤ 1 := by
      by_contra! two
      obtain ⟨i,j,ii,jj,ij⟩ := one_lt_card_iff.mp two
      have aij := smallAdj (mem_compl.mpr (mem_sdiff.mp ii).2) (mem_compl.mpr (mem_sdiff.mp jj).2) ij
        (eq i ii).2 (eq j jj).2
      exact neighbor_independent G sat.prop x i j (mem_sdiff.mp ii).1 (mem_sdiff.mp jj).1 aij
    have sumD := card_sdiff_add_card_inter (G.neighborFinset x) S
    change R.card + n x = _ at sumD
    rw [G.card_neighborFinset_eq_degree] at sumD
    have nx := (eq y ry).1
    have xe : x = e := by by_contra h; have := regular x h; omega
    have c := clean (xe ▸ mem_compl.mp hx)
    have dy := regular y (fun h => ((G.mem_neighborFinset _ _).mp hy).ne (xe.trans h.symm))
    have h := one y (mem_compl.mpr ys); have ny := (eq y ry).2; omega
  let L := Sᶜ.filter fun x => n x ≤ 4
  have nn (x) (same : G.neighborFinset x = S) : n x = 9 := by simp [n,mask,same,nine]
  have account (x) (hx : x ∈ Sᶜ) :
      n x + (if n x ≤ 4 then 1 else 0) ≤ 5 + (if G.neighborFinset x = S then 4 else 0) := by
    by_cases same : G.neighborFinset x = S
    · simp [nn x same,same]
    · have h := high x hx same; simp only [if_neg same]; split <;> omega
  have tally := sum_le_sum account
  simp only [sum_add_distrib,total,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    mul_zero,add_zero,thirteen] at tally
  change w + L.card ≤ 13*5 + C.card*4 at tally
  let B := Sᶜ.filter fun x => n x = 3
  have fewSmall : B.card ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp big
    have edge {i j : V} (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) : G.Adj i j :=
      smallAdj (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge hx hy xy,edge hx hz xz,edge hy hz yz⟩)
  have lb (x) (hx : x ∈ Sᶜ) : 4 + (if G.neighborFinset x = S then 5 else 0) ≤
      n x + (if n x = 3 then 1 else 0) := by
    by_cases same : G.neighborFinset x = S
    · simp [same,nn x same]
    · have := lower x hx; simp only [if_neg same]; split <;> omega
  have count := sum_le_sum lb
  simp only [sum_add_distrib,total,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    thirteen,mul_zero,add_zero] at count
  change 13*4 + C.card*5 ≤ w + B.card at count
  have three : 3 ≤ C.card := by
    by_contra! few
    let M := insert e (L ∪ C)
    have msize : M.card ≤ 1 + (L.card + C.card) :=
      (card_insert_le _ _).trans (by have := card_union_le L C; omega)
    have diff : ¬ Sᶜ ⊆ M := by intro h; have := card_le_card h; omega
    obtain ⟨x,out,omitX⟩ := not_subset.mp diff
    have xe : x ≠ e := fun h => omitX (mem_insert.mpr (Or.inl h))
    have notL : ¬ n x ≤ 4 := fun h => omitX (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨out,h⟩)))
    have dif : G.neighborFinset x ≠ S := fun h => omitX (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨out,h⟩)))
    have nx : n x = 5 := by have := high x out dif; omega
    have sub : G.neighborFinset x \ S ⊆ L := by
      intro y hy
      have k := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1)
      exact mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hy).2,by omega⟩
    have b := card_le_card sub
    have h := card_sdiff_add_card_inter (G.neighborFinset x) S
    change (G.neighborFinset x \ S).card + n x = _ at h
    rw [G.card_neighborFinset_eq_degree] at h
    have := regular x xe; omega
  exact ⟨three,by omega,high⟩

private theorem low_sum (A : Finset V) (e : V) (de : G.degree e = 7)
    (db : ∀ x ∈ Aᶜ, x ≠ e → G.degree x = 8) (K : Finset V) (kl : K ⊆ Aᶜ) :
    (∑ x ∈ K, G.degree x) ≤ K.card * 8 ∧ K.card * 8 ≤ (∑ x ∈ K, G.degree x) + 1 := by
  classical
  have each (x) (hx : x ∈ K) : G.degree x + (if x=e then 1 else 0) = 8 := by
    by_cases h : x = e
    · subst x; simp [de]
    · simp [h,db x (kl hx) h]
  have h := sum_congr rfl each
  simp only [sum_add_distrib,sum_ite_eq',sum_const,Nat.nsmul_eq_mul] at h
  by_cases k : e ∈ K <;> simp [k] at h <;> omega

private theorem split_seven (A : Finset V) (size : A.card = 7)
    (classes : ∀ {a}, a ∈ A → let C := A.filter fun x => G.neighborFinset x = G.neighborFinset a
                              3 ≤ C.card ∧ C.card ≤ 4) :
    let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
    ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 3 ∧ (twins b).card = 4 ∧ twins a ∪ twins b = A := by
  classical
  intro twins
  have separate {u v : V} (different : G.neighborFinset u ≠ G.neighborFinset v) :
      Disjoint (twins u) (twins v) := Finset.disjoint_left.mpr fun _ x y =>
    different ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have cx := (show 3 ≤ (twins x).card ∧ (twins x).card ≤ 4 from classes hx)
  have dif := card_sdiff_of_subset (show twins x ⊆ A from filter_subset _ _)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A \ twins x).card by omega)
  obtain ⟨ya,yx⟩ := mem_sdiff.mp hy
  have cy := (show 3 ≤ (twins y).card ∧ (twins y).card ≤ 4 from classes ya)
  have other : G.neighborFinset y ≠ G.neighborFinset x := fun eq => yx (mem_filter.mpr ⟨ya,eq⟩)
  let W := twins x ∪ twins y
  have wsize : W.card = (twins x).card + (twins y).card := card_union_of_disjoint (separate other.symm)
  have sub : W ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have whole : W = A := by
    by_contra no
    have gap := card_sdiff_of_subset sub
    have strict := card_lt_card (ssubset_of_subset_of_ne sub no)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A \ W).card by omega)
    obtain ⟨za,zw⟩ := mem_sdiff.mp hz
    have zx : G.neighborFinset z ≠ G.neighborFinset x := fun eq => zw (mem_union_left _ (mem_filter.mpr ⟨za,eq⟩))
    have zy : G.neighborFinset z ≠ G.neighborFinset y := fun eq => zw (mem_union_right _ (mem_filter.mpr ⟨za,eq⟩))
    have inc : twins z ⊆ A \ W := by
      intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1,?_⟩
      intro h
      exact (mem_union.mp h).elim (fun k => Finset.disjoint_left.mp (separate zx) hv k)
        (fun k => Finset.disjoint_left.mp (separate zy) hv k)
    have zz := (show 3 ≤ (twins z).card ∧ (twins z).card ≤ 4 from classes za)
    have h := card_le_card inc
    omega
  rw [whole,size] at wsize
  by_cases three : (twins x).card = 3
  · exact ⟨x,hx,y,ya,three,by omega,whole⟩
  · exact ⟨y,ya,x,hx,by omega,by omega,(union_comm _ _).trans whole⟩

private theorem seven_classes (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) (A : Finset V) (size : A.card = 7)
    (e : V) (de : G.degree e = 7) (ia : Independent G A)
    (da : ∀ x, x ∈ A ↔ G.degree x = 9) (db : ∀ x ∈ Aᶜ, x ≠ e → G.degree x = 8) :
    let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
    ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 3 ∧ (twins b).card = 4 ∧ twins a ∪ twins b = A ∧
      (G.neighborFinset a ∩ G.neighborFinset b).card = 5 := by
  classical
  intro twins
  have low {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h =>
    ia a ha x h ((G.mem_neighborFinset _ _).mp hx)
  have regular (x) (ne : x ≠ e) : 8 ≤ G.degree x := by
    by_cases h : x ∈ A
    · rw [(da x).mp h]; decide
    · rw [db x (mem_compl.mpr h) ne]
  have classes {a} (ha : a ∈ A) : (3 ≤ (twins a).card ∧ (twins a).card ≤ 4) ∧
      ∀ x ∉ G.neighborFinset a, G.neighborFinset x ≠ G.neighborFinset a →
        (mask G (G.neighborFinset a) x).card ≤ 5 := by
    obtain ⟨lo,hi,prop⟩ := exceptional_root G sat order mass.le bad e a de regular ((da a).mp ha)
      (fun x hx ne => db x (low ha hx) ne)
    have eq : (G.neighborFinset a)ᶜ.filter (fun x => G.neighborFinset x = G.neighborFinset a) = twins a := by
      ext x
      simp only [twins,mem_filter,mem_compl]
      constructor
      · rintro ⟨_,same⟩
        have dx : G.degree x = 9 := by simpa only [G.card_neighborFinset_eq_degree,(da a).mp ha] using congrArg Finset.card same
        exact ⟨(da x).mpr dx,same⟩
      · rintro ⟨hx,same⟩
        exact ⟨fun n => (mem_compl.mp (low ha n)) hx,same⟩
    rw [eq] at lo hi
    exact ⟨⟨lo,hi⟩,fun x hx => prop x (mem_compl.mpr hx)⟩
  have sides := split_seven G A size (fun h => (classes h).1)
  obtain ⟨a,ha,b,hb,x3,y4,cover⟩ := sides
  change (twins a).card = 3 at x3
  change (twins b).card = 4 at y4
  change twins a ∪ twins b = A at cover
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have different : T ≠ S := by
    intro eq
    have c : twins b = twins a := by simp only [twins,show G.neighborFinset b = G.neighborFinset a from eq]
    have cc := congrArg Finset.card c
    omega
  have high := (classes ha).2 b (fun h => (mem_compl.mp (low ha h)) hb) different
  change (T ∩ S).card ≤ 5 at high
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have it : Independent G (twins b) := fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have dis : Disjoint S (twins b) := Finset.disjoint_left.mpr fun x hx h => mem_compl.mp (low ha hx) (mem_filter.mp h).1
  have eq := transfer G S _ dis ind it
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ twins b)) := by by_contra! h; exact bad ⟨_,h⟩
  have row (v) (hv : v ∈ twins b) : (mask G S v).card = (T ∩ S).card := by rw [mask,(mem_filter.mp hv).2]
  rw [sum_congr rfl row,sum_congr rfl (fun x (hx : x ∈ twins b) => (da x).mp (mem_filter.mp hx).1),mass] at eq
  simp only [sum_const,Nat.nsmul_eq_mul,y4] at eq
  have deg := (low_sum G A e de db S (low ha)).2
  have s9 : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  rw [s9] at deg
  exact ⟨a,ha,b,hb,x3,y4,cover,by change (S ∩ T).card = 5; rw [inter_comm]; omega⟩

private theorem mask_add (x : V) (B C : Finset V) (dis : Disjoint B C) :
    (mask G (B ∪ C) x).card = (mask G B x).card + (mask G C x).card := by
  have h : Disjoint (mask G B x) (mask G C x) := dis.mono inter_subset_right inter_subset_right
  simp only [mask,inter_union_distrib_left]
  exact card_union_of_disjoint h


private theorem class_rows {A X Y S T : Finset V}
    (whole : X ∪ Y = A) (dif : S ≠ T) (sl : S ⊆ Aᶜ) (tl : T ⊆ Aᶜ)
    (indS : Independent G S) (indT : Independent G T)
    (xlow : X ⊆ A) (ylow : Y ⊆ A)
    (sx : ∀ z ∈ X, G.neighborFinset z = S) (ty : ∀ z ∈ Y, G.neighborFinset z = T) :
    let F := S ∩ T
    let P := S \ T
    let Q := T \ S
    let U := Aᶜ \ (S ∪ T)
    (∀ x ∈ P, G.degree x = X.card + (mask G Q x).card + (mask G U x).card) ∧
    (∀ x ∈ Q, G.degree x = Y.card + (mask G P x).card + (mask G U x).card) ∧
    (∀ x ∈ F, G.degree x = A.card + (mask G U x).card) ∧
    (∀ x ∈ U, G.degree x = (mask G F x).card + (mask G P x).card + (mask G Q x).card + (mask G U x).card) := by
  classical
  intro F P Q U
  have pl : P ⊆ Aᶜ := sdiff_subset.trans sl
  have ql : Q ⊆ Aᶜ := sdiff_subset.trans tl
  have ul : U ⊆ Aᶜ := sdiff_subset
  have fl : F ⊆ Aᶜ := inter_subset_left.trans sl
  have dis1 : Disjoint A F := Finset.disjoint_left.mpr fun x hx hf => (mem_compl.mp (fl hf)) hx
  have dis2 : Disjoint (A ∪ F) P := by
    apply Finset.disjoint_left.mpr; intro x h p
    exact (mem_union.mp h).elim (fun ax => (mem_compl.mp (pl p)) ax)
      (fun f => (mem_sdiff.mp p).2 (mem_inter.mp f).2)
  have dis3 : Disjoint (A ∪ F ∪ P) Q := by
    apply Finset.disjoint_left.mpr; intro x h q
    rcases mem_union.mp h with af|p
    · exact (mem_union.mp af).elim (fun ax => (mem_compl.mp (ql q)) ax)
        (fun f => (mem_sdiff.mp q).2 (mem_inter.mp f).1)
    · exact (mem_sdiff.mp q).2 (mem_sdiff.mp p).1
  have sides : F ∪ P ∪ Q = S ∪ T := by ext x; simp [F,P,Q]; tauto
  have dis4 : Disjoint (A ∪ F ∪ P ∪ Q) U := by
    rw [union_assoc (A ∪ F),union_assoc A,← union_assoc F,sides]
    apply Finset.disjoint_left.mpr; intro x h u
    exact (mem_union.mp h).elim (fun ax => (mem_compl.mp (ul u)) ax) (mem_sdiff.mp u).2
  have parts : A ∪ F ∪ P ∪ Q ∪ U = univ := by
    rw [union_assoc (A ∪ F),union_assoc A,← union_assoc F,sides]
    ext x
    simp [U]; tauto
  have ledger (x : V) : G.degree x = (mask G A x).card + (mask G F x).card +
      (mask G P x).card + (mask G Q x).card + (mask G U x).card := by
    rw [← mask_add G x _ _ dis1,← mask_add G x _ _ dis2,← mask_add G x _ _ dis3,← mask_add G x _ _ dis4,parts]
    simp [mask]
  have highSet (x) (R : Finset V) (hR : R ⊆ A) (h : ∀ z ∈ A, G.Adj z x ↔ z ∈ R) :
      mask G A x = R := by
    ext z; constructor
    · intro hz; obtain ⟨ng,az⟩ := mem_inter.mp hz
      exact (h z az).mp ((G.mem_neighborFinset _ _).mp ng).symm
    · intro rz; exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((h z (hR rz)).mpr rz).symm,hR rz⟩
  have ax {z x : V} (zx : z ∈ X) : G.Adj z x ↔ x ∈ S := by
    rw [← G.mem_neighborFinset z x,sx z zx]
  have ay {z x : V} (zy : z ∈ Y) : G.Adj z x ↔ x ∈ T := by
    rw [← G.mem_neighborFinset z x,ty z zy]
  have disXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr; intro z xx yy
    have h : S = T := (sx z xx).symm.trans (ty z yy)
    exact dif h
  have aP (x) (px : x ∈ P) : mask G A x = X := by
    apply highSet x X xlow
    intro z az; rw [← whole] at az
    rcases mem_union.mp az with xx|yy
    · exact iff_of_true ((ax xx).mpr (mem_sdiff.mp px).1) xx
    · exact iff_of_false (fun h => (mem_sdiff.mp px).2 ((ay yy).mp h)) (fun h => Finset.disjoint_left.mp disXY h yy)
  have aQ (x) (qx : x ∈ Q) : mask G A x = Y := by
    apply highSet x Y ylow
    intro z az; rw [← whole] at az
    rcases mem_union.mp az with xx|yy
    · exact iff_of_false (fun h => (mem_sdiff.mp qx).2 ((ax xx).mp h)) (Finset.disjoint_left.mp disXY xx)
    · exact iff_of_true ((ay yy).mpr (mem_sdiff.mp qx).1) yy
  have aF (x) (fx : x ∈ F) : mask G A x = A := by
    apply highSet x A (Subset.rfl)
    intro z az
    refine iff_of_true ?_ az
    rw [← whole] at az
    exact (mem_union.mp az).elim (fun xx => (ax xx).mpr (mem_inter.mp fx).1)
      (fun yy => (ay yy).mpr (mem_inter.mp fx).2)
  have aU (x) (ux : x ∈ U) : mask G A x = ∅ := by
    apply highSet x ∅ (empty_subset _)
    intro z az; rw [← whole] at az
    refine iff_of_false (fun h => (mem_sdiff.mp ux).2 ?_) (notMem_empty _)
    exact (mem_union.mp az).elim (fun xx => mem_union_left _ ((ax xx).mp h))
      (fun yy => mem_union_right _ ((ay yy).mp h))
  have empty {C K : Finset V} {x : V} (ic : Independent G C) (hx : x ∈ C) (sub : K ⊆ C) :
      mask G K x = ∅ := eq_empty_iff_forall_notMem.mpr fun y h =>
    ic x hx y (sub (mem_inter.mp h).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have rowP (x) (px : x ∈ P) : G.degree x = X.card + (mask G Q x).card + (mask G U x).card := by
    have h := ledger x
    rw [aP x px,empty indS (mem_sdiff.mp px).1 (show F ⊆ S from inter_subset_left),
      empty indS (mem_sdiff.mp px).1 (show P ⊆ S from sdiff_subset)] at h
    simpa using h
  have rowQ (x) (qx : x ∈ Q) : G.degree x = Y.card + (mask G P x).card + (mask G U x).card := by
    have h := ledger x
    rw [aQ x qx,empty indT (mem_sdiff.mp qx).1 (show F ⊆ T from inter_subset_right),
      empty indT (mem_sdiff.mp qx).1 (show Q ⊆ T from sdiff_subset)] at h
    simpa using h
  refine ⟨rowP,rowQ,?_,?_⟩
  · intro x hx
    have h := ledger x
    rw [aF x hx,empty indS (mem_inter.mp hx).1 (show F ⊆ S from inter_subset_left),
      empty indS (mem_inter.mp hx).1 (show P ⊆ S from sdiff_subset),
      empty indT (mem_inter.mp hx).2 (show Q ⊆ T from sdiff_subset)] at h
    simpa using h
  · intro x hx; simpa [aU x hx] using ledger x

private theorem seven_impossible (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) (A : Finset V) (size : A.card = 7)
    (e : V) (de : G.degree e = 7) (ia : Independent G A)
    (da : ∀ x, x ∈ A ↔ G.degree x = 9) (db : ∀ x ∈ Aᶜ, x ≠ e → G.degree x = 8) : False := by
  classical
  let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
  obtain ⟨a,ha,b,hb,x3,y4,whole,overlap⟩ := seven_classes G sat order mass bad A size e de ia da db
  let X := twins a
  let Y := twins b
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  let F := S ∩ T
  let P := S \ T
  let Q := T \ S
  let U := Aᶜ \ (S ∪ T)
  change X.card = 3 at x3
  change Y.card = 4 at y4
  change X ∪ Y = A at whole
  change F.card = 5 at overlap
  have low {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h =>
    ia v hv x h ((G.mem_neighborFinset _ _).mp hx)
  have nineS : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nineT : T.card = 9 := (G.card_neighborFinset_eq_degree b).trans ((da b).mp hb)
  have rev : (T ∩ S).card = 5 := (congrArg Finset.card (inter_comm _ _)).trans overlap
  have fourP : P.card = 4 := by
    have h := card_sdiff_add_card_inter S T; change P.card + F.card = S.card at h; omega
  have fourQ : Q.card = 4 := by
    have h := card_sdiff_add_card_inter T S; change Q.card + (T ∩ S).card = T.card at h; omega
  have sl : S ⊆ Aᶜ := low ha
  have tl : T ⊆ Aᶜ := low hb
  have two : U.card = 2 := by
    have p := card_union_add_card_inter S T
    change _ + F.card = _ at p
    have u := card_sdiff_of_subset (union_subset sl tl)
    change U.card = _ at u
    rw [card_compl,order,size] at u
    omega
  have pl : P ⊆ Aᶜ := sdiff_subset.trans sl
  have ql : Q ⊆ Aᶜ := sdiff_subset.trans tl
  have ul : U ⊆ Aᶜ := sdiff_subset
  have fl : F ⊆ Aᶜ := inter_subset_left.trans sl
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have dif : S ≠ T := by intro eq; change (S ∩ T).card = 5 at overlap; rw [eq,inter_self,nineT] at overlap; contradiction
  obtain ⟨rowP,rowQ,rowF',rowU⟩ := class_rows G whole dif sl tl indS indT
    (show X ⊆ A from filter_subset _ _) (show Y ⊆ A from filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hy => (mem_filter.mp hy).2)
  rw [x3] at rowP
  rw [y4] at rowQ
  change ∀ x ∈ P, G.degree x = 3 + (mask G Q x).card + (mask G U x).card at rowP
  change ∀ x ∈ Q, G.degree x = 4 + (mask G P x).card + (mask G U x).card at rowQ
  change ∀ x ∈ F, G.degree x = A.card + (mask G U x).card at rowF'
  change ∀ x ∈ U, G.degree x = (mask G F x).card + (mask G P x).card + (mask G Q x).card + (mask G U x).card at rowU
  have rowF (x) (fx : x ∈ F) : (mask G U x).card ≤ 1 := by
    have h := rowF' x fx
    rw [size] at h
    by_cases xe : x = e
    · subst x; rw [de] at h; omega
    · rw [db x (fl fx) xe] at h; omega
  let m := ∑ x ∈ P, (mask G Q x).card
  let p := ∑ x ∈ U, (mask G P x).card
  let q := ∑ x ∈ U, (mask G Q x).card
  let f := ∑ x ∈ U, (mask G F x).card
  let z := ∑ x ∈ U, (mask G U x).card
  have sp := sum_congr rfl rowP
  simp only [sum_add_distrib,sum_const,fourP,Nat.nsmul_eq_mul] at sp
  rw [internal_sum G P U] at sp
  change (∑ x ∈ P, G.degree x) = 4*3 + m + p at sp
  have sq := sum_congr rfl rowQ
  simp only [sum_add_distrib,sum_const,fourQ,Nat.nsmul_eq_mul] at sq
  rw [internal_sum G Q P,internal_sum G Q U] at sq
  change (∑ x ∈ Q, G.degree x) = 4*4 + m + q at sq
  have su := sum_congr rfl rowU
  simp only [sum_add_distrib] at su
  change (∑ x ∈ U, G.degree x) = f+p+q+z at su
  have lp := low_sum G A e de db P pl
  have lq := low_sum G A e de db Q ql
  have lu := low_sum G A e de db U ul
  rw [fourP,sp] at lp
  rw [fourQ,sq] at lq
  rw [two,su] at lu
  have ff := sum_le_sum rowF
  rw [internal_sum G F U] at ff
  change f ≤ ∑ _x ∈ F, 1 at ff
  simp only [sum_const,overlap,Nat.nsmul_eq_mul] at ff
  obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp two
  have hu : u ∈ U := uv ▸ mem_insert_self _ _
  have hv : v ∈ U := uv ▸ mem_insert_of_mem (mem_singleton_self _)
  have puv : p = (mask G P u).card + (mask G P v).card := by simp only [p,uv,sum_pair ne]
  have quv : q = (mask G Q u).card + (mask G Q v).card := by simp only [q,uv,sum_pair ne]
  have zv : z = (if G.Adj u v then 2 else 0) := by
    by_cases edge : G.Adj u v <;> simp [z,uv,sum_pair ne,mask,Finset.inter_insert_of_mem,
      edge,G.adj_comm v u]
  have noEdge : ¬ G.Adj u v := by
    intro edge
    have h := card_le_card (show mask G P u ∪ mask G P v ⊆ P from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop P edge),fourP] at h
    rw [if_pos edge] at zv
    omega
  rw [if_neg noEdge] at zv
  have manyP : 7 ≤ p := by omega
  have manyQ : 3 ≤ q := by omega
  have maxP (x : V) : (mask G P x).card ≤ 4 := (card_le_card (show mask G P x ⊆ P from inter_subset_right)).trans_eq fourP
  obtain ⟨j,ju,jp,jq⟩ : ∃ j ∈ U, 3 ≤ (mask G P j).card ∧ 2 ≤ (mask G Q j).card := by
    have bu := maxP u; have bv := maxP v
    by_cases h : 2 ≤ (mask G Q u).card
    · exact ⟨u,hu,by omega,h⟩
    · exact ⟨v,hv,by omega,by omega⟩
  have missing : ¬ mask G P j ⊆ {e} := by
    intro sub
    have h := card_le_card sub; simp only [card_singleton] at h; omega
  obtain ⟨i,ih,ie⟩ := not_subset.mp missing
  have px := (mem_inter.mp ih).2
  have d8 := db i (pl px) (fun eq => ie (mem_singleton.mpr eq))
  have ji := (G.mem_neighborFinset _ _).mp (mem_inter.mp ih).1
  have r := rowP i px
  have uq := card_le_card (show mask G Q j ∪ mask G Q i ⊆ Q from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G sat.prop Q ji),fourQ] at uq
  have uu := (card_le_card (show mask G U i ⊆ U from inter_subset_right)).trans_eq two
  omega

/-- Every maximal triangle-free graph with 22 vertices, 91 edges and degrees
at most nine becomes bipartite after deleting at most seventeen edges. -/
theorem maximal_degree_nine_91 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 91) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter fun x => G.degree x = 9
  obtain ⟨size,ind,e,_,de,low⟩ := only_seven_91 G sat order cap mass bad
  exact seven_impossible G sat order mass bad A size e de ind (fun x => by simp [A]) low

private theorem nonsaturated_single_edge (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (dense : 87 ≤ G.edgeFinset.card)
    (sat : ¬ Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (next : ∀ H : SimpleGraph V, H.CliqueFree 3 → (∀ x, H.degree x ≤ 9) →
      G.edgeFinset.card < H.edgeFinset.card → (∃ u v, H = G ⊔ edge u v) → ∃ c : V → Bool, lossOn H univ c ≤ 34) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x = 9
  let δ (x : V) := 8 - G.degree x
  have lim := (obstruction_profile G ht order cap bad).2.1
  change A.card ≤ 8 at lim
  have account := deficit_identity G order cap
  change (∑ x ∈ Aᶜ, δ x) + 2 * G.edgeFinset.card = 176 + A.card at account
  have total := sum_add_sum_compl A δ
  have noCost : (∑ x ∈ A, δ x) = 0 := sum_eq_zero fun x hx => by
    have d : G.degree x = 9 := (mem_filter.mp hx).2
    simp [δ,d]
  rw [noCost,zero_add] at total
  obtain ⟨K,gk,tk⟩ := (not_maximal_iff_exists_gt (P := fun K : SimpleGraph V => K.CliqueFree 3) ht).mp sat
  have extra : ∃ u v, K.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! no
    exact gk.not_ge (fun x y adj => no x y adj)
  obtain ⟨u,v,uv,missing⟩ := extra
  have smallEnd {i j : V} (ij : K.Adj i j) (notOld : ¬ G.Adj i j) : G.degree i ≤ 8 := by
    by_contra! large
    have di : G.degree i = 9 := by have := cap i; omega
    let S := G.neighborFinset i
    have independentS : Independent G S := fun x hx y hy => neighbor_independent G ht i x y hx hy
    have ns : S.card = 9 := (G.card_neighborFinset_eq_degree i).trans di
    have absent (x) (hx : x ∈ S) : ¬ G.Adj j x := fun h => tk _ (is3Clique_triple_iff.mpr
      ⟨ij,gk.le ((G.mem_neighborFinset _ _).mp hx),gk.le h⟩)
    have ind : Independent G (insert j S) := by
      intro x hx y hy adj
      rcases mem_insert.mp hx with ax|xs
      · subst x
        rcases mem_insert.mp hy with ay|ys
        · subst y; exact G.loopless.irrefl _ adj
        · exact absent _ ys adj
      · rcases mem_insert.mp hy with ay|ys
        · subst y; exact absent _ xs adj.symm
        · exact independentS _ xs _ ys adj
    have cut := independent_identity G _ ind
    have fresh : j ∉ S := fun h => notOld ((G.mem_neighborFinset _ _).mp h)
    have sz : (insert j S).card = 10 := by rw [card_insert_of_notMem fresh,ns]
    have lower := sum_le_sum (s := insert j S) (f := fun _ => 8) (g := fun x => G.degree x + δ x)
      (fun x _ => by dsimp [δ]; omega)
    simp only [sum_const,Nat.nsmul_eq_mul,sz,sum_add_distrib] at lower
    have bd := sum_le_univ_sum_of_nonneg (s := insert j S) (f := δ) (fun _ => Nat.zero_le _)
    exact bad ⟨fun x => decide (x ∈ insert j S),by omega⟩
  have du := smallEnd uv missing
  have dv := smallEnd uv.symm (fun h => missing h.symm)
  let H := G ⊔ edge u v
  have le : H ≤ K := sup_le gk.le ((edge_le_iff K).mpr (Or.inr uv))
  have tri : H.CliqueFree 3 := fun s h => tk s ⟨h.1.mono le,h.2⟩
  have hc (x : V) : H.degree x ≤ 9 := by
    by_cases xu : x = u
    · subst x
      have sub : H.neighborFinset u ⊆ insert v (G.neighborFinset u) := by
        intro y hy
        rcases (H.mem_neighborFinset _ _).mp hy with a|b
        · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr a)
        · rcases ((edge_adj ..).mp b).1 with h|h
          · exact mem_insert.mpr (Or.inl h.2)
          · exact (uv.ne h.1).elim
      have k := (card_le_card sub).trans (card_insert_le _ _)
      rw [H.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at k; omega
    · have sub : H.neighborFinset x ⊆ (if x=v then insert u (G.neighborFinset x) else G.neighborFinset x) := by
        intro y hy
        rcases (H.mem_neighborFinset _ _).mp hy with a|b
        · split <;> simp [(G.mem_neighborFinset _ _).mpr a]
        · rcases ((edge_adj ..).mp b).1 with h|h
          · exact (xu h.1).elim
          · rw [if_pos h.1]; exact mem_insert.mpr (Or.inl h.2)
      have k := card_le_card sub
      by_cases xv : x = v
      · subst x; rw [if_pos rfl] at k
        have b := k.trans (card_insert_le _ _)
        rw [H.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at b; omega
      · rw [if_neg xv,H.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at k
        exact k.trans (cap x)
  have more : G.edgeFinset.card < H.edgeFinset.card := by
    change _ < (G ⊔ edge u v).edgeFinset.card
    rw [G.card_edgeFinset_sup_edge missing uv.ne]; omega
  obtain ⟨c,win⟩ := next H tri (fun x => by
    convert! hc x using 1; congr 1; exact Subsingleton.elim _ _) (by
    convert! more using 1; congr 2; exact Subsingleton.elim _ _) ⟨u,v,rfl⟩
  apply bad
  refine ⟨c,le_trans ?_ win⟩
  apply sum_le_sum; intro x _
  apply sum_le_sum; intro y _
  by_cases same : G.Adj x y ∧ c x = c y
  · have bigger : H.Adj x y ∧ c x = c y := ⟨Or.inl same.1,same.2⟩
    simp [mono,same,bigger]
  · simp [mono,same]

/-- An addable edge in a graph with at least 87 edges either gives the cut
immediately, or can be added while retaining maximum degree at most nine. -/
theorem nonsaturated_step_from_87 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (dense : 87 ≤ G.edgeFinset.card)
    (sat : ¬ Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (next : ∀ H : SimpleGraph V, H.CliqueFree 3 → (∀ x, H.degree x ≤ 9) →
      G.edgeFinset.card < H.edgeFinset.card → ∃ c : V → Bool, lossOn H univ c ≤ 34) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 :=
  nonsaturated_single_edge G ht order cap dense sat (fun H tri hc inc _ => next H tri hc inc)

/-- The seventeen-deletion bound for arbitrary triangle-free graphs on twenty-two
vertices of maximum degree at most nine and at least 91 edges. -/
theorem degree_nine_from_91 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (edges : 91 ≤ G.edgeFinset.card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases many : 92 ≤ G.edgeFinset.card
  · exact degree_nine_from_92 G ht order cap many
  have mass : G.edgeFinset.card = 91 := by omega
  by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  · exact maximal_degree_nine_91 G sat order cap mass
  exact nonsaturated_step_from_87 G ht order cap (by omega) sat
    (fun H tri hc added => degree_nine_from_92 H tri order hc (by omega))

/-- Degree sequences still possible at 90 edges. -/
theorem frontier_90 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    4 ≤ A.card ∧ A.card ≤ 8 ∧ (∑ x ∈ Aᶜ, (8 - G.degree x)) + 4 = A.card := by
  classical
  intro A
  have up := (obstruction_profile G ht order cap bad).2.1
  change A.card ≤ 8 at up
  have h := deficit_identity G order cap
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 2 * G.edgeFinset.card = 176 + A.card at h
  omega

private theorem high_twins_eq {A : Finset V} (ia : Independent G A)
    (da : ∀ x, x ∈ A ↔ G.degree x = 9) {a : V} (ha : a ∈ A) :
    (G.neighborFinset a)ᶜ.filter (fun x => G.neighborFinset x = G.neighborFinset a) =
      A.filter (fun x => G.neighborFinset x = G.neighborFinset a) := by
  ext x
  simp only [mem_filter,mem_compl]
  constructor
  · rintro ⟨_,e⟩
    exact ⟨(da x).mpr (by simpa only [G.card_neighborFinset_eq_degree,(da a).mp ha] using congrArg Finset.card e),e⟩
  · rintro ⟨hx,e⟩
    exact ⟨fun h => ia a ha x hx ((G.mem_neighborFinset _ _).mp h),e⟩

/-- Two disjoint twin classes of size at least three cannot fit among five vertices. -/
private theorem one_class {A : Finset V} (small : A.card ≤ 5)
    (size : ∀ a ∈ A, 3 ≤ (A.filter fun x => G.neighborFinset x = G.neighborFinset a).card)
    {a : V} (ha : a ∈ A) {b : V} (hb : b ∈ A) : G.neighborFinset b = G.neighborFinset a := by
  by_contra no
  let C (r : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset r
  have dis : Disjoint (C a) (C b) := disjoint_left.mpr fun x hx hy =>
    no ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have h := card_le_card (show C a ∪ C b ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at h
  have pa : 3 ≤ (C a).card := size a ha
  have pb : 3 ≤ (C b).card := size b hb
  omega

/-- A triangle-free four-regular graph on nine vertices would be bipartite
by the Andrásfai–Erdős–Sós bound. Its eighteen edges cannot be the sum of
the degrees in one bipartition class. -/
private theorem no_four_regular_nine (ht : G.CliqueFree 3) (T : Finset V) (nine : T.card = 9)
    (reg : ∀ x ∈ T, (mask G T x).card = 4) : False := by
  classical
  let H := G.induce (T : Set V)
  have ht' : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      (show G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val from ⟨xy,xz,yz⟩))
  have ord : Fintype.card (T : Set V) = 9 := by rw [← Set.toFinset_card]; simpa using nine
  let : Nonempty (T : Set V) := Fintype.card_pos_iff.mp (by omega)
  have four (x : (T : Set V)) : H.degree x = 4 := by
    let emb := Function.Embedding.subtype (· ∈ (T : Set V))
    have mapped : (H.neighborFinset x).map emb = mask G T x := by
      ext z
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_map.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy),y.prop⟩
      · intro h
        obtain ⟨nz,tz⟩ := mem_inter.mp h
        exact mem_map.mpr ⟨⟨z,tz⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp nz),rfl⟩
    have eq := congrArg Finset.card mapped
    simpa only [card_map,H.card_neighborFinset_eq_degree,reg x x.prop] using eq
  have hm := H.le_minDegree_of_forall_le_degree 4 (fun x => (four x).ge)
  have hc : H.IsBipartite := SimpleGraph.colorable_of_cliqueFree_lt_minDegree ht' (by rw [ord]; exact hm)
  obtain ⟨s,t,bi⟩ := hc.exists_isBipartiteWith
  have hf : H.IsBipartiteWith (s.toFinset : Finset (T : Set V)) (t.toFinset : Finset (T : Set V)) := by simpa using bi
  have side := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hf
  have twice := H.sum_degrees_eq_twice_card_edges
  simp only [four,sum_const,card_univ,ord,Nat.nsmul_eq_mul] at side twice
  omega

/-- At ninety edges and exactly four degree-nine vertices, saturation forces
either a seventeen-deletion cut or a four-regular triangle-free graph on nine vertices. -/
theorem four_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (four : (univ.filter (fun x => G.degree x = 9)).card = 4) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 4 at four
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have slack := (frontier_90 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 4 = A.card at slack
  have db (x) (hx : x ∈ Aᶜ) : G.degree x = 8 := by
    have h := single_le_sum (f := fun y => 8 - G.degree y) (fun _ _ => Nat.zero_le _) hx
    have ne := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  have minD (x) : 8 ≤ G.degree x := by
    by_cases hx : x ∈ A
    · rw [(da x).mp hx]; decide
    · rw [db x (mem_compl.mpr hx)]
  have low {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h =>
    ia a ha x h ((G.mem_neighborFinset _ _).mp hx)
  have root {a} (ha : a ∈ A) := root_twins_91 G sat order minD (by omega) bad a ((da a).mp ha)
    (fun x hx => db x (low ha hx))
  have classes (a) (ha : a ∈ A) : 3 ≤ (A.filter fun x => G.neighborFinset x = G.neighborFinset a).card := by
    rw [← high_twins_eq G ia da ha]; exact (root ha).1.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let S := G.neighborFinset a
  let T := Sᶜ \ A
  have same {x} (hx : x ∈ A) : G.neighborFinset x = S := one_class G (by omega) classes ha hx
  have ns : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have sub : A ⊆ Sᶜ := fun x hx => mem_compl.mpr fun h => (mem_compl.mp (low ha h)) hx
  have nine : T.card = 9 := by rw [show T.card = Sᶜ.card - A.card from card_sdiff_of_subset sub,card_compl,order,ns,four]
  have minFour (x) (hx : x ∈ T) : 4 ≤ (mask G S x).card := ((root ha).2 x (mem_sdiff.mp hx).1).1
  have F (x) (hx : x ∈ S) : (mask G Sᶜ x).card = 8 := by
    have out : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun h =>
      neighbor_independent G sat.prop a x y hx h ((G.mem_neighborFinset _ _).mp hy)
    simpa [mask,inter_eq_left.mpr out] using db x (low ha hx)
  have total := internal_sum G Sᶜ S
  rw [sum_congr rfl F,sum_const,ns,Nat.nsmul_eq_mul] at total
  have eq := sum_sdiff sub (f := fun x => (mask G S x).card)
  have high (x) (hx : x ∈ A) : (mask G S x).card = 9 := by simp [mask,same hx,ns]
  rw [sum_congr rfl high,sum_const,four,Nat.nsmul_eq_mul,total] at eq
  change (∑ x ∈ T, (mask G S x).card) + 4*9 = 9*8 at eq
  have exactly (x) (hx : x ∈ T) : (mask G S x).card = 4 := by
    have other := sum_le_sum (s := T.erase x) (fun y hy => minFour y (mem_of_mem_erase hy))
    have split := sum_erase_add T (fun y => (mask G S y).card) hx
    simp only [sum_const,card_erase_of_mem hx,nine,Nat.nsmul_eq_mul] at other
    have := minFour x hx; omega
  apply no_four_regular_nine G sat.prop T nine
  intro x hx
  have hs := mem_sdiff.mp hx
  have part : G.neighborFinset x ⊆ S ∪ T := by
    intro y hy
    by_cases ys : y ∈ S
    · exact mem_union_left _ ys
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ys,fun ya => ?_⟩)
      have rev := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm
      rw [same ya] at rev; exact (mem_compl.mp hs.1) rev
  have dis : Disjoint S T := disjoint_left.mpr fun y hy h => (mem_compl.mp (mem_sdiff.mp h).1) hy
  have split := mask_add G x S T dis
  have full : (mask G (S ∪ T) x).card = G.degree x := by simp [mask,inter_eq_left.mpr part]
  rw [full,db x (mem_compl.mpr hs.2),exactly x hx] at split
  omega

private theorem one_defect (A : Finset V) (da : ∀ x, x ∈ A ↔ G.degree x = 9)
    (cap : ∀ x, G.degree x ≤ 9) (slack : (∑ x ∈ Aᶜ, (8-G.degree x)) = 1) :
    ∃ e, G.degree e = 7 ∧ ∀ x ∈ Aᶜ, x ≠ e → G.degree x = 8 := by
  classical
  have low (x) (hx : x ∈ Aᶜ) : G.degree x = 7 ∨ G.degree x = 8 := by
    have bound := cap x
    have ne := mt (da x).mpr (mem_compl.mp hx)
    have one := single_le_sum (f := fun y => 8 - G.degree y) (fun _ _ => Nat.zero_le _) hx
    omega
  have each (x) (hx : x ∈ Aᶜ) : 8 - G.degree x = if G.degree x = 7 then 1 else 0 := by
    rcases low x hx with h|h <;> simp [h]
  have count := sum_congr rfl each
  simp only [sum_boole,Nat.cast_id] at count
  obtain ⟨e,he⟩ := card_eq_one.mp (show (Aᶜ.filter fun x => G.degree x = 7).card = 1 by omega)
  have emem : e ∈ Aᶜ.filter (fun x => G.degree x = 7) := he ▸ mem_singleton_self e
  have de := (mem_filter.mp emem).2
  have db (x) (hx : x ∈ Aᶜ) (ne : x ≠ e) : G.degree x = 8 := by
    apply (low x hx).resolve_left
    intro seven
    have ex : x ∈ Aᶜ.filter (fun x => G.degree x = 7) := mem_filter.mpr ⟨hx,seven⟩
    rw [he,mem_singleton] at ex; exact ne ex
  exact ⟨e,de,db⟩

/-- With five degree-nine vertices a failure would produce just one twin class
among them, but every such class has size at most four. -/
theorem five_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (five : (univ.filter (fun x => G.degree x = 9)).card = 5) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 5 at five
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have slack := (frontier_90 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 4 = A.card at slack
  obtain ⟨e,de,db⟩ := one_defect G A da cap (by omega)
  have regular (x) (ne : x ≠ e) : 8 ≤ G.degree x := by
    by_cases hx : x ∈ A
    · rw [(da x).mp hx]; decide
    · rw [db x (mem_compl.mpr hx) ne]
  have sizes (a) (ha : a ∈ A) :
      let C := A.filter (fun x => G.neighborFinset x = G.neighborFinset a)
      3 ≤ C.card ∧ C.card ≤ 4 := by
    obtain ⟨lo,hi,_⟩ := exceptional_root G sat order (by omega) bad e a de regular ((da a).mp ha)
      (fun x hx ne => db x (mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp hx)) ne)
    rw [high_twins_eq G ia da ha] at lo hi
    exact ⟨lo,hi⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have same {b} (hb : b ∈ A) : G.neighborFinset b = G.neighborFinset a :=
    one_class G (show A.card ≤ 5 by omega) (fun x hx => (sizes x hx).1) ha hb
  have all : A.filter (fun x => G.neighborFinset x = G.neighborFinset a) = A :=
    filter_true_of_mem (fun x hx => same hx)
  have hi := (sizes a ha).2
  rw [all,five] at hi
  omega

/-- When every residual vertex meets a nine-vertex independent neighborhood
in at least four places, saturation makes residual adjacency exactly
disjointness of those attachments. -/
private theorem residual_disjoint_iff (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (S T : Finset V) (nine : S.card = 9) (near : ∀ x ∈ T, 4 ≤ (mask G S x).card)
    (cover : ∀ x ∈ T, G.neighborFinset x ⊆ S ∪ T) {x y} (hx : x ∈ T) (hy : y ∈ T) :
    G.Adj x y ↔ Disjoint (mask G S x) (mask G S y) := by
  classical
  refine ⟨mask_disjoint G sat.prop S,?_⟩
  intro dis
  by_contra no
  have ne : x ≠ y := by
    rintro rfl
    have e := disjoint_self.mp dis
    have n := near x hx; rw [e] at n; change 4 ≤ 0 at n; omega
  obtain ⟨s,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne no
  have one : s.card = 1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  have xz : G.Adj x z := cx.1 (by simp) (by simp) (by simpa using ix)
  have yz : G.Adj y z := cy.1 (by simp) (by simp) (by simpa using iy)
  have zt : z ∈ T := by
    rcases mem_union.mp (cover x hx ((G.mem_neighborFinset _ _).mpr xz)) with zs|zt
    · exact (disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,zs⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,zs⟩)).elim
    · exact zt
  have sep := disjoint_union_left.mpr ⟨mask_disjoint G sat.prop S xz,mask_disjoint G sat.prop S yz⟩
  have k := card_le_card (show (mask G S x ∪ mask G S y) ∪ mask G S z ⊆ S from
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis,nine] at k
  have := near x hx; have := near y hy; have := near z zt; omega

/-- The only degree-nine counts left at ninety edges are six, seven and eight. -/
theorem remaining_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    6 ≤ A.card ∧ A.card ≤ 8 ∧ (∑ x ∈ Aᶜ, (8 - G.degree x)) + 4 = A.card := by
  classical
  intro A
  obtain ⟨lo,hi,deficit⟩ := frontier_90 G sat.prop order cap mass bad
  change 4 ≤ A.card at lo
  have noFour : A.card ≠ 4 := fun h => bad (four_nines_90 G sat order cap mass h)
  have noFive : A.card ≠ 5 := fun h => bad (five_nines_90 G sat order cap mass h)
  exact ⟨by omega,hi,deficit⟩

private theorem high_root_small_deficit (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card ≤ 90)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    (A : Finset V) (D : ℕ) (smallD : D + G.edgeFinset.card ≤ 93) (wide : 3 < D → D = 4 ∧ A.card = 6) (size : G.edgeFinset.card + D < A.card + 88) (capA : A.card ≤ 8) (ia : Independent G A)
    (da : ∀ x, x ∈ A ↔ G.degree x = 9) (low : ∀ x ∈ Aᶜ, G.degree x ≤ 8)
    (budget : (∑ x ∈ Aᶜ, (8-G.degree x)) = D) (a : V) (ha : a ∈ A) :
    let S := G.neighborFinset a
    let C := A.filter fun x => G.neighborFinset x = S
    (3 ≤ C.card ∧ C.card ≤ 4) ∧ 72 - D ≤ (∑ x ∈ S, G.degree x) ∧
      (∀ x ∈ A, G.neighborFinset x ≠ S → (mask G S x).card ≤ 5) ∧
      (G.edgeFinset.card ≤ 89 → D ≤ 2 → C.card ≤ 3) := by
  classical
  intro S C
  let n (x : V) := (mask G S x).card
  let δ (x : V) := 8 - G.degree x
  let w := ∑ x ∈ S, G.degree x
  have s9 : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card = 13 := by rw [card_compl,order,s9]
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have sl : S ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp hx)
  have outside : A ⊆ Sᶜ := fun x hx => mem_compl.mpr fun sx => (mem_compl.mp (sl sx)) hx
  have d8 (x) : 8 ≤ G.degree x + δ x := by dsimp [δ]; omega
  have allD : (∑ x, δ x) = D := by
    have h := sum_add_sum_compl A δ
    have z : (∑ x ∈ A, δ x) = 0 := sum_eq_zero fun x hx => by simp [δ,(da x).mp hx]
    rw [z,zero_add] at h
    exact h.symm.trans budget
  have sums (R : Finset V) : 8 * R.card ≤ (∑ x ∈ R, G.degree x) + ∑ x ∈ R, δ x := by
    have h := sum_le_sum (s := R) (fun x _ => d8 x)
    simpa only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,Nat.mul_comm 8] using h
  have ws := sums S
  change _ ≤ w + _ at ws
  rw [s9] at ws
  have bound (R : Finset V) : (∑ x ∈ R, δ x) ≤ D := by
    rw [← allD]; exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have lowerW : 72 - D ≤ w := by have h := bound S; omega
  have upperW : w ≤ 72 := by
    have h := sum_le_sum (s := S) (fun x hx => low x (sl hx))
    simpa only [sum_const,Nat.nsmul_eq_mul,s9] using h
  have sw (R : Finset V) (sub : R ⊆ Sᶜ) (it : Independent G R) :
      90 + 8 * R.card + (∑ x ∈ (S ∪ R)ᶜ, δ x) ≤ 2 * (∑ x ∈ R, n x) + D + G.edgeFinset.card := by
    have dis : Disjoint S R := disjoint_left.mpr fun x sx rx => (mem_compl.mp (sub rx)) sx
    have eq := transfer G S R dis ind it
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ R)) := by by_contra! h; exact bad ⟨_,h⟩
    have part := sum_add_sum_compl (S ∪ R) δ
    rw [sum_union dis,allD] at part
    have ds := sums R
    change _ + 2 * (w + _) = 2 * G.edgeFinset.card + 4 * ∑ x ∈ R, n x at eq
    omega
  have lower (x) (hx : x ∈ Sᶜ) : 3 ≤ n x := by
    have h := sw {x} (singleton_subset_iff.mpr hx)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    simp only [card_singleton,sum_singleton] at h; omega
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have sub : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),s9] at h
  have adjacent {x y : V} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) (ne : x ≠ y) (nx : n x = 3) (ny : n y = 3) :
      G.Adj x y := by
    by_contra no
    have sub : ({x,y}:Finset V) ⊆ Sᶜ := insert_subset hx (singleton_subset_iff.mpr hy)
    have it : Independent G {x,y} := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      all_goals first | exact G.loopless.irrefl _ | exact no | exact fun h => no h.symm
    have h := sw {x,y} sub it
    simp only [card_pair ne,sum_pair ne,nx,ny] at h
    omega
  have exceptional (x) (hx : x ∈ Sᶜ) (dif : G.neighborFinset x ≠ S) (hi : 6 ≤ n x) :
      n x = 6 ∧ G.degree x = 7 := by
    let R := G.neighborFinset x \ S
    have no : ¬ G.neighborFinset x ⊆ S := fun sub => dif (equal_of_neighbor_subset G sat sub)
    obtain ⟨y,hy,ys⟩ := not_subset.mp no
    have ry : y ∈ R := mem_sdiff.mpr ⟨hy,ys⟩
    have sub : R ⊆ Sᶜ := fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2
    have eq (v) (hv : v ∈ R) : n x = 6 ∧ n v = 3 := by
      have p := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1)
      have l := lower v (sub hv); omega
    have card : R.card ≤ 1 := by
      by_contra! two
      obtain ⟨i,j,ih,jh,ne⟩ := one_lt_card_iff.mp two
      exact neighbor_independent G sat.prop x i j (mem_sdiff.mp ih).1 (mem_sdiff.mp jh).1
        (adjacent (sub ih) (sub jh) ne (eq i ih).2 (eq j jh).2)
    have d := card_sdiff_add_card_inter (G.neighborFinset x) S
    change R.card + n x = _ at d
    rw [G.card_neighborFinset_eq_degree] at d
    have pos := card_pos.mpr ⟨y,ry⟩; have nx := (eq y ry).1
    exact ⟨nx,by omega⟩
  have high (x) (ax : x ∈ A) (dif : G.neighborFinset x ≠ S) : n x ≤ 5 := by
    by_contra! hi
    have h := (exceptional x (outside ax) dif hi).2
    have nine := (da x).mp ax; omega
  have inc : (∑ x ∈ Sᶜ, n x) = w := by
    rw [show (∑ x ∈ Sᶜ, n x) = ∑ x ∈ S, (mask G Sᶜ x).card from internal_sum G Sᶜ S]
    apply sum_congr rfl; intro x hx
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun h =>
      ind x hx y h ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  let L := Sᶜ.filter fun x => n x ≤ 4
  let B := Sᶜ.filter fun x => n x = 3
  have nn (x) (same : G.neighborFinset x = S) : n x = 9 := by simp [n,mask,same,s9]
  have eqC : (Sᶜ.filter fun x => G.neighborFinset x = S) = C := high_twins_eq G ia da ha
  have fewSmall : B.card ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp big
    have edge {i j : V} (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) : G.Adj i j :=
      adjacent (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge hx hy xy,edge hx hz xz,edge hy hz yz⟩)
  have lhs (x) (hx : x ∈ Sᶜ) : 4 + (if G.neighborFinset x = S then 5 else 0) ≤
      n x + (if n x = 3 then 1 else 0) := by
    by_cases same : G.neighborFinset x = S
    · simp [same,nn x same]
    · have := lower x hx; simp only [if_neg same]; split <;> omega
  have ceiling := sum_le_sum lhs
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    co,mul_zero,add_zero,eqC] at ceiling
  change 13*4 + C.card*5 ≤ w + B.card at ceiling
  let E := Sᶜ.filter fun x => n x = 6
  have charge (x) (hx : x ∈ E) : δ x = 1 := by
    obtain ⟨out,eq⟩ := mem_filter.mp hx
    have notTwin : G.neighborFinset x ≠ S := fun tw => by have := nn x tw; omega
    have d := (exceptional x out notTwin eq.ge).2
    simp [δ,d]
  have sep : Disjoint S E := disjoint_left.mpr fun _ h e => (mem_compl.mp (mem_filter.mp e).1) h
  have budgetE := bound (S ∪ E)
  rw [sum_union sep,sum_congr rfl charge,sum_const,Nat.nsmul_eq_mul,mul_one] at budgetE
  have rhs (x) (hx : x ∈ Sᶜ) : n x + (if n x ≤ 4 then 1 else 0) + (if n x = 3 then 1 else 0) ≤
      5 + (if G.neighborFinset x = S then 4 else 0) + (if n x = 6 then 1 else 0) := by
    by_cases same : G.neighborFinset x = S
    · simp [nn x same,same]
    · by_cases big : 6 ≤ n x
      · simp [same,(exceptional x hx same big).1]
      · have lo := lower x hx
        simp only [if_neg same]; split <;> split <;> split <;> omega
  have tally := sum_le_sum rhs
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    mul_zero,add_zero,co,eqC] at tally
  change w + L.card + B.card ≤ 13*5 + C.card*4 + E.card at tally
  have three : 3 ≤ C.card := by
    by_contra! few
    have limited : L.card ≤ 1 + D := by omega
    have no : ¬ A ⊆ C ∪ L := by
      intro h
      let K := A \ C
      have sub : K ⊆ A := sdiff_subset
      have it : Independent G K := fun x hx y hy => ia x (sub hx) y (sub hy)
      have dis : Disjoint S K := disjoint_left.mpr fun _ sx kx => (mem_compl.mp (outside (sub kx))) sx
      have eq := transfer G S K dis ind it
      have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ K)) := by by_contra! yes; exact bad ⟨_,yes⟩
      have within := sum_le_sum (s := K) (f := n) (g := fun _ => 4) (fun x hx =>
        (mem_filter.mp ((mem_union.mp (h (sub hx))).resolve_left (mem_sdiff.mp hx).2)).2)
      rw [sum_const,Nat.nsmul_eq_mul] at within
      rw [sum_congr rfl (fun x (kx : x ∈ K) => (da x).mp (sub kx)),sum_const,Nat.nsmul_eq_mul] at eq
      change _ + 2 * (w + K.card*9) = 2*G.edgeFinset.card + 4*∑ x ∈ K, n x at eq
      have count : K.card = A.card - C.card := card_sdiff_of_subset (filter_subset _ _)
      omega
    obtain ⟨x,ax,omitX⟩ := not_subset.mp no
    have dif : G.neighborFinset x ≠ S := fun e => omitX (mem_union_left _ (mem_filter.mpr ⟨ax,e⟩))
    have notL : ¬ n x ≤ 4 := fun e => omitX (mem_union_right _ (mem_filter.mpr ⟨outside ax,e⟩))
    have nx : n x = 5 := by have := high x ax dif; omega
    let R (v : V) := G.neighborFinset v \ S
    have rest (v) : (R v).card + n v = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact card_sdiff_add_card_inter _ _
    have rx : (R x).card = 4 := by have := rest x; have := (da x).mp ax; omega
    have into {u} (nu : 5 ≤ n u) : R u ⊆ L := fun z hz => by
      have k := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1)
      exact mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hz).2,by omega⟩
    have subX := into nx.ge
    have lmin := card_le_card subX
    have dlim : D ≤ 4 := by omega
    have blim : L.card + B.card ≤ 5 := by omega
    have complement {v y} (e : G.Adj v y) (nv : 5 ≤ n v) (ny : n y = 4) :
        mask G S v = S \ mask G S y := by
      have dis := mask_disjoint G sat.prop S e
      have sub : mask G S v ⊆ S \ mask G S y := fun z hz => mem_sdiff.mpr
        ⟨(mem_inter.mp hz).2,fun k => disjoint_left.mp dis hz k⟩
      apply eq_of_subset_of_card_le sub
      rw [card_sdiff_of_subset (show mask G S y ⊆ S from inter_subset_right),s9]
      change 9 - n y ≤ n v; omega
    let U := Sᶜ \ (A ∪ L)
    have nonU : U.Nonempty := by
      have cardA : A.card + L.card < 13 := by omega
      by_contra! h
      have sub : Sᶜ ⊆ A ∪ L := by simpa [U,sdiff_eq_empty_iff_subset] using h
      have := card_le_card sub; have := card_union_le A L; omega
    have uout {u} (hu : u ∈ U) : u ∈ Sᶜ := (mem_sdiff.mp hu).1
    have ua {u} (hu : u ∈ U) : u ∉ A := fun ay => (mem_sdiff.mp hu).2 (mem_union_left _ ay)
    have nu {u} (hu : u ∈ U) : 5 ≤ n u := by
      by_contra! h
      exact (mem_sdiff.mp hu).2 (mem_union_right _ (mem_filter.mpr ⟨uout hu,by omega⟩))
    have nonR {u} (hu : u ∈ U) : (R u).Nonempty := by
      by_contra! h
      have sub : G.neighborFinset u ⊆ S := by simpa [R,sdiff_eq_empty_iff_subset] using h
      have eq := equal_of_neighbor_subset G sat sub
      exact ua hu ((da u).mpr (by exact (G.card_neighborFinset_eq_degree u).symm.trans ((congrArg Finset.card eq).trans s9)))
    have contradictU {u} (hu : u ∈ U) (eq : mask G S u = mask G S x) (out : R u ⊆ R x) : False := by
      have sub : G.neighborFinset u ⊆ G.neighborFinset x := by
        intro z zu; by_cases zs : z ∈ S
        · have h : z ∈ mask G S u := mem_inter.mpr ⟨zu,zs⟩; rw [eq] at h; exact (mem_inter.mp h).1
        · exact (mem_sdiff.mp (out (mem_sdiff.mpr ⟨zu,zs⟩))).1
      have same := equal_of_neighbor_subset G sat sub
      exact ua hu ((da u).mpr (by simpa only [G.card_neighborFinset_eq_degree,(da x).mp ax] using congrArg Finset.card same))
    by_cases four : L.card = 4
    · have fills : R x = L := eq_of_subset_of_card_le subX (by omega)
      have badsmall {u y} (hu : u ∈ U) (hy : y ∈ R u) : y ∈ B := by
        have yl := into (nu hu) hy
        obtain ⟨yo,le4⟩ := mem_filter.mp yl
        refine mem_filter.mpr ⟨yo,?_⟩
        have lo := lower y yo
        by_contra ne
        have ny : n y = 4 := by omega
        have yx : y ∈ R x := fills ▸ yl
        have eq := (complement ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1) (nu hu) ny).trans
          (complement ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yx).1) nx.ge ny).symm
        exact contradictU hu eq (fills ▸ into (nu hu))
      obtain ⟨u,hu⟩ := nonU
      obtain ⟨y,hy⟩ := nonR hu
      have yb := badsmall hu hy
      have b1 : B.card = 1 := by have := card_pos.mpr (show B.Nonempty from ⟨y,yb⟩); omega
      have unique {z} (hz : z ∈ B) : z = y := card_le_one.mp b1.le _ hz _ yb
      have yl : y ∈ L := into (nu hu) hy
      have ny := (mem_filter.mp yb).2
      have ya : y ∉ A := fun ay => ia x ax y ay ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (show y ∈ R x from fills ▸ yl)).1)
      have others : Sᶜ \ (C ∪ L) ⊆ R y := by
        intro v hv
        obtain ⟨vo,missing⟩ := mem_sdiff.mp hv
        have vl : v ∉ L := fun h => missing (mem_union_right _ h)
        have n5 : 5 ≤ n v := by by_contra! h; exact vl (mem_filter.mpr ⟨vo,by omega⟩)
        have yv : y ∈ R v := by
          by_cases va : v ∈ A
          · have notC : G.neighborFinset v ≠ S := fun h => missing (mem_union_left _ (mem_filter.mpr ⟨va,h⟩))
            have hi := high v va notC
            have d := rest v; rw [(da v).mp va] at d
            have eq := eq_of_subset_of_card_le (into n5) (by omega)
            exact eq ▸ yl
          · have vu : v ∈ U := mem_sdiff.mpr ⟨vo,fun k => (mem_union.mp k).elim va vl⟩
            obtain ⟨z,hz⟩ := nonR vu
            exact unique (badsmall vu hz) ▸ hz
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yv).1).symm,mem_compl.mp vo⟩
      have count := card_le_card others
      have total := card_sdiff_add_card_inter (Sᶜ) (C ∪ L)
      have boundC := card_le_card (show Sᶜ ∩ (C ∪ L) ⊆ C ∪ L from inter_subset_right)
      have boundCL := card_union_le C L
      have d := rest y; have dy := low y (mem_compl.mpr ya); omega
    · have five : L.card = 5 := by omega
      have empty : B.card = 0 := by omega
      have near (v) (vo : v ∈ Sᶜ) : 4 ≤ n v := by
        have := lower v vo
        by_contra! h
        have pos := card_pos.mpr (show B.Nonempty from ⟨v,mem_filter.mpr ⟨vo,by omega⟩⟩); omega
      have smaller (u) (hu : u ∈ U) : n u = 5 := by
        obtain ⟨v,hv⟩ := nonR hu
        have d := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1)
        have := near v (mem_compl.mpr (mem_sdiff.mp hv).2); have := nu hu; omega
      have e0 : E = ∅ := eq_empty_iff_forall_notMem.mpr fun v ev => by
        obtain ⟨vo,n6⟩ := mem_filter.mp ev
        have va : v ∉ A := fun av => by
          have notTwin : G.neighborFinset v ≠ S := fun tw => by have := nn v tw; omega
          have := high v av notTwin; omega
        have vu : v ∈ U := mem_sdiff.mpr ⟨vo,fun k => (mem_union.mp k).elim va
          (fun vl => by have := (mem_filter.mp vl).2; omega)⟩
        have := smaller v vu; omega
      rw [e0,card_empty] at tally
      obtain ⟨u,hu⟩ := nonU
      have part := sum_add_sum_compl S δ
      rw [allD] at part
      have lack := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (uout hu)
      have du := d8 u
      have residual := rest u; have n5 := smaller u hu
      have inter : (R u ∩ R x).Nonempty := by
        have h := card_union_add_card_inter (R u) (R x)
        have boundR := card_le_card (union_subset (into (nu hu)) subX)
        exact card_pos.mp (by omega)
      obtain ⟨y,hy⟩ := inter
      obtain ⟨yu,yx⟩ := mem_inter.mp hy
      have yl := mem_filter.mp (subX yx)
      have n4 : n y = 4 := by have := near y yl.1; omega
      have eq := (complement ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yu).1) (nu hu) n4).trans
        (complement ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yx).1) nx.ge n4).symm
      apply contradictU hu eq
      intro z hz
      obtain ⟨zu,zs⟩ := mem_sdiff.mp hz
      have sep := mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp zu)
      rw [eq] at sep
      have edge := (residual_disjoint_iff G sat S Sᶜ s9 near (by simp) (outside ax) (mem_compl.mpr zs)).2 sep
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,zs⟩
  refine ⟨⟨three,by omega⟩,lowerW,high,?_⟩
  intro below twoD
  have none : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    obtain ⟨ox,eq⟩ := mem_filter.mp hx
    have h := sw {x} (singleton_subset_iff.mpr ox)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    simp only [card_singleton,sum_singleton,eq] at h; omega
  have cut := independent_identity G S ind
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ S)) := by by_contra! yes; exact bad ⟨_,yes⟩
  change _ + 2*w = _ at cut
  rw [none,card_empty] at ceiling
  omega

/-- Count crossing edges from their endpoint in S, once per edge. -/
private theorem general_cut (S : Finset V) :
    lossOn G univ (fun x => decide (x ∈ S)) + 2 * ∑ x ∈ S, (G.neighborFinset x \ S).card =
      2 * G.edgeFinset.card := by
  classical
  let c (x : V) := decide (x ∈ S)
  let e (x y : V) : ℕ := if x ∈ S ∧ y ∉ S ∧ G.Adj x y then 1 else 0
  have each (x y : V) :
      (if G.Adj x y ∧ c x = c y then 1 else 0) + e x y + e y x = arc G x y := by
    by_cases a : G.Adj x y <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [arc, e, c, G.adj_comm y x, a, hx, hy]
  have row (x : V) : (∑ y, e x y) = if x ∈ S then (G.neighborFinset x \ S).card else 0 := by
    by_cases hx : x ∈ S
    · have eq : univ.filter (fun y => y ∉ S ∧ G.Adj x y) = G.neighborFinset x \ S := by
        ext; simp [and_comm]
      simp only [e,hx,true_and,if_true,sum_boole,Nat.cast_id,eq]
    · simp [e,hx]
  have base : (∑ x, ∑ y, e x y) = ∑ x ∈ S, (G.neighborFinset x \ S).card := by simp_rw [row]; simp
  have rev : (∑ x, ∑ y, e y x) = ∑ x ∈ S, (G.neighborFinset x \ S).card := sum_comm.trans base
  have total := congrArg (fun t : V → V → ℕ => ∑ x, ∑ y, t x y)
    (funext fun x => funext fun y => each x y)
  simp only [sum_add_distrib,base,rev,arc_sum,G.sum_degrees_eq_twice_card_edges] at total
  change lossOn G univ c + _ = _
  unfold lossOn mono
  omega

private theorem three_internal (ht : G.CliqueFree 3) (U : Finset V) (three : U.card = 3) :
    (∑ x ∈ U, (mask G U x).card) ≤ 4 := by
  classical
  have row (x : V) : (mask G U x).card = ∑ y ∈ U, arc G x y := by
    rw [show mask G U x = U.filter (G.Adj x) by ext; simp [mask,and_comm]]
    simp [arc]
  simp_rw [row]
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp three
  have tri : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := fun k =>
    ht _ (SimpleGraph.is3Clique_triple_iff.mpr k)
  have noX : x ∉ ({y,z}:Finset V) := by simp [xy,xz]
  simp only [sum_insert noX,sum_pair yz]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x z <;> by_cases c : G.Adj y z
  all_goals simp_all [arc,G.adj_comm y x,G.adj_comm z x,G.adj_comm z y]

/-- Six degree-nine vertices in a hypothetical failure at masses 89 and 90 split
into two twin triples. Their nine-element neighborhoods intersect in four or five vertices, and in five at mass 90. -/
private theorem two_triples (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 90 ∨ G.edgeFinset.card = 89)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    (A : Finset V) (size : A.card = 6) (ia : Independent G A)
    (da : ∀ x, x ∈ A ↔ G.degree x = 9) (low : ∀ x ∈ Aᶜ, G.degree x ≤ 8)
    (D : ℕ) (budget : (∑ x ∈ Aᶜ, (8-G.degree x)) = D) (total : D + 2 * G.edgeFinset.card = 182) :
    let twins (v : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset v
    ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 3 ∧ (twins b).card = 3 ∧ twins a ∪ twins b = A ∧
      let t := (G.neighborFinset a ∩ G.neighborFinset b).card
      4 ≤ t ∧ t ≤ 5 ∧ (D = 2 → t = 5) := by
  classical
  intro twins
  have root {a} (ha : a ∈ A) := high_root_small_deficit G sat order (by omega) bad A D (by omega) (by omega) (by omega) (by omega) ia da low budget a ha
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have ca : 3 ≤ (twins a).card ∧ (twins a).card ≤ 4 := (root ha).1
  have gap := card_sdiff_of_subset (show twins a ⊆ A from filter_subset _ _)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A \ twins a).card by omega)
  obtain ⟨ba,bt⟩ := mem_sdiff.mp hb
  have cb : 3 ≤ (twins b).card ∧ (twins b).card ≤ 4 := (root ba).1
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have dif : T ≠ S := fun e => bt (mem_filter.mpr ⟨ba,e⟩)
  have dt : Disjoint (twins a) (twins b) := disjoint_left.mpr fun x hx hy =>
    dif ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have sub : twins a ∪ twins b ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have num := card_le_card sub
  rw [card_union_of_disjoint dt] at num
  have exactA := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dt]; omega)
  have y3 : (twins b).card = 3 := by omega
  have upper := (root ha).2.2.1 b ba dif
  change (T ∩ S).card ≤ 5 at upper
  have ds : Disjoint S (twins b) := disjoint_left.mpr fun _ sx ux => ia a ha _ (mem_filter.mp ux).1 ((G.mem_neighborFinset _ _).mp sx)
  have h := transfer G S (twins b) ds (fun x hx y hy => neighbor_independent G sat.prop a x y hx hy)
    (fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have row (v) (hv : v ∈ twins b) : (mask G S v).card = (T ∩ S).card := by rw [mask,(mem_filter.mp hv).2]
  rw [sum_congr rfl row,sum_congr rfl (fun v (hv : v ∈ twins b) => (da v).mp (mem_filter.mp hv).1)] at h
  simp only [sum_const,Nat.nsmul_eq_mul,y3] at h
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ twins b)) := by by_contra! yes; exact bad ⟨_,yes⟩
  have score : 72-D ≤ ∑ x ∈ S, G.degree x := (root ha).2.1
  exact ⟨a,ha,b,ba,by omega,y3,exactA,by dsimp only; change 4 ≤ (S ∩ T).card ∧ _; rw [inter_comm S T]; omega⟩

/-- Count crossing edges of the cut containing the high vertices and all
vertices outside their two neighborhoods. -/
private theorem high_side_balance (A U : Finset V) (ia : Independent G A) (ul : U ⊆ Aᶜ)
    (noHigh : ∀ {u}, u ∈ U → G.neighborFinset u ⊆ Aᶜ)
    (da : ∀ x ∈ A, G.degree x = 9) (lo : ∀ x ∈ U, G.degree x ≤ 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    A.card*9 + U.card*8 + 18 ≤ G.edgeFinset.card + (∑ x ∈ U, (mask G U x).card) + ∑ x ∈ U, (8 - G.degree x) := by
  classical
  let δ (x : V) := 8 - G.degree x
  let K := A ∪ U
  have dis : Disjoint A U := disjoint_left.mpr fun x hx ux => (mem_compl.mp (ul ux)) hx
  have cut := general_cut G K
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ K)) := by by_contra! yes; exact bad ⟨_,yes⟩
  have high (x) (hx : x ∈ A) : (G.neighborFinset x \ K).card = 9 := by
    have sep : Disjoint (G.neighborFinset x) K := disjoint_left.mpr fun y ny ky => by
      rcases mem_union.mp ky with ay|uy
      · exact ia x hx y ay ((G.mem_neighborFinset _ _).mp ny)
      · exact mem_compl.mp (noHigh uy ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ny).symm)) hx
    rw [sdiff_eq_left.mpr sep,G.card_neighborFinset_eq_degree,da x hx]
  change _ + 2 * ∑ x ∈ A ∪ U, _ = _ at cut
  rw [sum_union dis,sum_congr rfl high,sum_const,Nat.nsmul_eq_mul] at cut
  have balance (x) (ux : x ∈ U) : (G.neighborFinset x \ K).card + (mask G U x).card + δ x = 8 := by
    have eq : G.neighborFinset x ∩ K = mask G U x := by
      ext y; simp only [K,mask,mem_inter,mem_union]
      exact ⟨fun ⟨ny,hy⟩ => ⟨ny,hy.resolve_left (mem_compl.mp (noHigh ux ny))⟩,fun ⟨ny,uy⟩ => ⟨ny,Or.inr uy⟩⟩
    have h := card_sdiff_add_card_inter (G.neighborFinset x) K
    rw [eq,G.card_neighborFinset_eq_degree] at h
    have := lo x ux; dsimp [δ]; omega
  have hsum := sum_congr rfl balance
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hsum
  change _ ≤ _ + ∑ x ∈ U, δ x
  omega

/-- At ninety edges the six high vertices cannot obstruct a seventeen-deletion cut.
The cut containing the highs and the three vertices outside both root neighborhoods
forces all degree deficit into those three vertices and forces a path on them. -/
theorem six_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 6 at six
  let δ (x : V) := 8 - G.degree x
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have slack := (frontier_90 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, δ x) + 4 = A.card at slack
  have budget : (∑ x ∈ Aᶜ, δ x) = 2 := by omega
  have lo (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  let twins (v : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset v
  obtain ⟨a,ha,b,ba,_,_,all,_,_,sharp⟩ := two_triples G sat order (Or.inl mass) bad A six ia da lo 2 budget (by omega)
  have h5 := sharp rfl
  change twins a ∪ twins b = A at all
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  change (S ∩ T).card = 5 at h5
  have low {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v hv x ax ((G.mem_neighborFinset _ _).mp hx)
  have nineS : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nineT : T.card = 9 := (G.card_neighborFinset_eq_degree b).trans ((da b).mp ba)
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  let U := Aᶜ \ (S ∪ T)
  have both : S ∪ T ⊆ Aᶜ := union_subset (low ha) (low ba)
  have three : U.card = 3 := by
    have h := card_union_add_card_inter S T
    have z := card_sdiff_of_subset both
    change U.card = _ at z
    rw [card_compl,order,six] at z; omega
  have noHigh {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ := by
    intro x adj
    refine mem_compl.mpr fun ax => (mem_sdiff.mp hu).2 ?_
    rw [← all] at ax
    have xu : u ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
    rcases mem_union.mp ax with h|h
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_left _ xu
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_right _ xu
  have counts := high_side_balance G A U ia sdiff_subset noHigh (fun x hx => (da x).mp hx)
    (fun x ux => lo x (mem_sdiff.mp ux).1) bad
  change A.card*9 + U.card*8 + 18 ≤ G.edgeFinset.card + (∑ x ∈ U, (mask G U x).card) + ∑ x ∈ U, δ x at counts
  have dpart := sum_sdiff (show U ⊆ Aᶜ from sdiff_subset) (f := δ)
  rw [budget] at dpart
  have ub := three_internal G sat.prop U three
  have saturated : (∑ x ∈ Aᶜ \ U, δ x) = 0 := by omega
  have path : (∑ x ∈ U, (mask G U x).card) = 4 := by omega
  have db (x) (hx : x ∈ Aᶜ) (outside : x ∉ U) : G.degree x = 8 := by
    have d := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hx,outside⟩)
    change 8 - G.degree x ≤ _ at d
    have := lo x hx; omega
  have middle : ∃ m ∈ U, 2 ≤ (mask G U m).card := by
    by_contra! none
    have bound := sum_le_sum (s := U) (g := fun _ => 1) (fun x hx => Nat.le_of_lt_succ (none x hx))
    simp only [sum_const,three,Nat.nsmul_eq_mul] at bound
    omega
  obtain ⟨m,hm,dm⟩ := middle
  have outsideS {x} (hx : x ∈ S) : x ∉ U := fun u => (mem_sdiff.mp u).2 (mem_union_left _ hx)
  have outsideT {x} (hx : x ∈ T) : x ∉ U := fun u => (mem_sdiff.mp u).2 (mem_union_right _ hx)
  have avoids (f) (hf : f ∈ S ∩ T) : ¬ G.Adj m f := by
    intro mf
    have allA : A ⊆ G.neighborFinset f := by
      intro x hx
      rw [← all] at hx
      apply (G.mem_neighborFinset _ _).mpr
      apply SimpleGraph.Adj.symm
      apply (G.mem_neighborFinset _ _).mp
      rcases mem_union.mp hx with h|h
      · rw [(mem_filter.mp h).2]; exact (mem_inter.mp hf).1
      · rw [(mem_filter.mp h).2]; exact (mem_inter.mp hf).2
    have neighbors : G.neighborFinset f \ A ⊆ U := by
      intro w hw
      obtain ⟨ng,wa⟩ := mem_sdiff.mp hw
      have edge := (G.mem_neighborFinset _ _).mp ng
      exact mem_sdiff.mpr ⟨mem_compl.mpr wa,fun k => (mem_union.mp k).elim
        (fun ws => indS f (mem_inter.mp hf).1 w ws edge)
        (fun wt => indT f (mem_inter.mp hf).2 w wt edge)⟩
    have neq := card_sdiff_of_subset allA
    rw [G.card_neighborFinset_eq_degree,db f (low ha (mem_inter.mp hf).1) (outsideS (mem_inter.mp hf).1),six] at neq
    have sub : G.neighborFinset f \ A ⊆ mask G U f := fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,neighbors h⟩
    have cardF := card_le_card sub
    have bound := card_le_card (show mask G U m ∪ mask G U f ⊆ U from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop U mf),three] at bound
    omega
  have ms : m ∉ S := fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)
  have mt : m ∉ T := fun h => (mem_sdiff.mp hm).2 (mem_union_right _ h)
  have sw (R : Finset V) (ir : Independent G R) (sz : R.card = 9)
      (clean : ∀ x ∈ R, G.degree x = 8) (out : m ∉ R) : G.degree m ≤ 2 * (mask G R m).card := by
    have ds : Disjoint R {m} := disjoint_singleton_right.mpr out
    have h := transfer G R {m} ds ir
      (fun x hx y hy => by simpa only [mem_singleton.mp hx,mem_singleton.mp hy] using G.loopless.irrefl m)
    have z : 34 < lossOn G univ (fun x => decide (x ∈ R ∪ {m})) := by by_contra! yes; exact bad ⟨_,yes⟩
    rw [sum_congr rfl clean,sum_const,sz,Nat.nsmul_eq_mul,mass] at h
    simp only [sum_singleton] at h
    omega
  have s4 := sw S indS nineS (fun x hx => db x (low ha hx) (outsideS hx)) ms
  have t4 := sw T indT nineT (fun x hx => db x (low ba hx) (outsideT hx)) mt
  have sep : Disjoint (mask G S m) (mask G T m) := Finset.disjoint_left.mpr fun f h k =>
    avoids f (mem_inter.mpr ⟨(mem_inter.mp h).2,(mem_inter.mp k).2⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have sepU : Disjoint (mask G S m ∪ mask G T m) (mask G U m) := by
    apply Finset.disjoint_left.mpr
    intro f h k
    exact (mem_sdiff.mp (mem_inter.mp k).2).2 ((mem_union.mp h).elim
      (fun z => mem_union_left _ (mem_inter.mp z).2) (fun z => mem_union_right _ (mem_inter.mp z).2))
  have bound := card_le_card (show (mask G S m ∪ mask G T m) ∪ mask G U m ⊆ G.neighborFinset m from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  rw [card_union_of_disjoint sepU,card_union_of_disjoint sep,G.card_neighborFinset_eq_degree] at bound
  omega

/-- Saturation forces a vertex whose entire neighborhood lies in an independent
set to be adjacent to every member of that set, provided the vertex is outside it. -/
private theorem complete_to_independent (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {A : Finset V} (ia : Independent G A) {x : V} (out : x ∉ A) (sub : G.neighborFinset x ⊆ A) :
    G.neighborFinset x = A := by
  apply Subset.antisymm sub
  intro a ha
  by_contra no
  obtain ⟨s,hx,ha',cx,ca⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat
    (show x ≠ a from fun e => out (e ▸ ha)) (fun edge => no ((G.mem_neighborFinset _ _).mpr edge))
  have one : s.card = 1 := by have h := cx.2; rw [card_insert_of_notMem hx] at h; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  have xz : G.Adj x z := cx.1 (by simp) (by simp) (by simpa using hx)
  have az : G.Adj a z := ca.1 (by simp) (by simp) (by simpa using ha')
  exact ia a ha z (sub ((G.mem_neighborFinset _ _).mpr xz)) az

/-- With eight high vertices the attachment counts into their independent set
are rigid. The exceptional alternative has a unique adjacent pair of degree six,
one seeing five high vertices and the other seeing the complementary three. -/
theorem eight_masks_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (eight : (univ.filter (fun x => G.degree x = 9)).card = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let n (x : V) := (G.neighborFinset x ∩ A).card
    let F := Aᶜ.filter fun x => n x = 8
    F.card = 4 ∧
      ((∀ x ∈ Aᶜ, n x = 4 ∨ n x = 8) ∨
        ∃ u ∈ Aᶜ, ∃ v ∈ Aᶜ, G.Adj u v ∧ G.degree u = 6 ∧ G.degree v = 6 ∧ n u = 5 ∧ n v = 3 ∧
          ∀ x ∈ Aᶜ, x ≠ u → x ≠ v → G.degree x = 8 ∧ (n x = 4 ∨ n x = 8)) := by
  classical
  intro A n F
  change A.card = 8 at eight
  let δ (x : V) := 8 - G.degree x
  let R (x : V) := G.neighborFinset x \ A
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have db (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun e => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap x; omega
  have slack := (frontier_90 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, δ x) + 4 = A.card at slack
  have budget : (∑ x ∈ Aᶜ, δ x) = 4 := by omega
  have small : Aᶜ.card = 14 := by rw [card_compl,order,eight]
  have sumA : (∑ x ∈ A, G.degree x) = 72 := by rw [sum_congr rfl da]; simp [eight]
  have total : (∑ x ∈ Aᶜ, n x) = 72 := by
    rw [show (∑ x ∈ Aᶜ, n x) = ∑ x ∈ A, (mask G Aᶜ x).card from internal_sum G Aᶜ A,← sumA]
    apply sum_congr rfl
    intro x hx
    have sub : G.neighborFinset x ⊆ Aᶜ := fun y hy => mem_compl.mpr fun ay =>
      ia x hx y ay ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  have stable (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 2 * n x := by
    have h := transfer G A {x} (disjoint_singleton_right.mpr (mem_compl.mp hx)) ia
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    have fail : 34 < lossOn G univ (fun y => decide (y ∈ A ∪ {x})) := by by_contra! yes; exact bad ⟨_,yes⟩
    rw [mass,sumA,sum_singleton,sum_singleton] at h
    change G.degree x ≤ 2 * (mask G A x).card; omega
  have pair {x y : V} (xy : G.Adj x y) : n x + n y ≤ 8 := by
    have s : mask G A x ∪ mask G A y ⊆ A := union_subset inter_subset_right inter_subset_right
    have k := card_le_card s
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop A xy),eight] at k
  have rest (x : V) : (R x).card + n x = G.degree x := by
    simpa only [R,n,G.card_neighborFinset_eq_degree] using card_sdiff_add_card_inter (G.neighborFinset x) A
  have full (x) (hx : x ∈ Aᶜ) (empty : R x = ∅) : n x = 8 := by
    have sub : G.neighborFinset x ⊆ A := sdiff_eq_empty_iff_subset.mp empty
    simp [n,complete_to_independent G sat ia (mem_compl.mp hx) sub,eight]
  have out {x y} (hy : y ∈ R x) : y ∈ Aᶜ := mem_compl.mpr (mem_sdiff.mp hy).2
  have edge {x y} (hy : y ∈ R x) : G.Adj x y := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
  have fresh (x) : x ∉ R x := fun h => G.loopless.irrefl _ (edge h)
  have waste (x) (hx : x ∈ Aᶜ) : δ x + ∑ y ∈ R x, δ y ≤ 4 := by
    have sub : insert x (R x) ⊆ Aᶜ := insert_subset hx (fun _ h => out h)
    have h := sum_le_sum_of_subset_of_nonneg (f := δ) sub (fun _ _ _ => Nat.zero_le _)
    rwa [sum_insert (fresh x),budget] at h
  have impaired {x} (hx : x ∈ Aᶜ) (big : 5 ≤ n x) (pos : (R x).Nonempty) :
      n x = 5 ∧ G.degree x = 6 ∧ ∀ y ∈ R x, n y = 3 ∧ G.degree y = 6 := by
    have dx := db x hx
    have r := rest x
    have p := card_pos.mpr pos
    have b := waste x hx
    obtain ⟨y,hy⟩ := pos
    have a := pair (edge hy)
    have sy := stable y (out hy)
    have defy := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) hy
    have nd : ∀ z ∈ R x, 2 ≤ δ z := by
      intro z hz; have := pair (edge hz); have := stable z (out hz); dsimp [δ]; omega
    have cost := sum_le_sum nd
    simp only [sum_const,Nat.nsmul_eq_mul] at cost
    have atMost : n x ≤ 5 := by
      by_contra! large
      have c := sum_le_sum (s := R x) (f := fun _ => 4) (g := δ) (fun z hz => by
        have := pair (edge hz); have := stable z (out hz); dsimp [δ]; omega)
      simp only [sum_const,Nat.nsmul_eq_mul] at c
      have dy : δ y = 8 - G.degree y := rfl
      have df : δ x = 8 - G.degree x := rfl
      omega
    have df : δ x = 8 - G.degree x := rfl
    refine ⟨by omega,by omega,?_⟩
    intro z hz
    have := pair (edge hz); have := stable z (out hz)
    have k := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) hz
    have dz : δ z = 8 - G.degree z := rfl
    constructor <;> omega
  by_cases mixed : ∃ x ∈ Aᶜ, 5 ≤ n x ∧ (R x).Nonempty
  · obtain ⟨u,hu,hi,hn⟩ := mixed
    obtain ⟨v,hv⟩ := (show ∃ v, v ∈ R u from hn)
    have uv := edge hv
    have vh := out hv
    have ne := uv.ne
    obtain ⟨n5,d6,restU⟩ := impaired hu hi hn
    obtain ⟨n3,v6⟩ := restU v hv
    have spent := sum_sdiff (show ({u,v}:Finset V) ⊆ Aᶜ from insert_subset hu (singleton_subset_iff.mpr vh)) (f := δ)
    rw [sum_pair ne,budget] at spent
    have regular (x) (hx : x ∈ Aᶜ) (xu : x ≠ u) (xv : x ≠ v) : G.degree x = 8 := by
      have h := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨hx,show x ∉ ({u,v}:Finset V) by simp [xu,xv]⟩)
      have := db x hx
      simp only [δ,d6,v6] at spent h
      omega
    have opts (x) (hx : x ∈ Aᶜ) (xu : x ≠ u) (xv : x ≠ v) : n x = 4 ∨ n x = 8 := by
      have d := regular x hx xu xv
      have l := stable x hx
      by_cases big : 5 ≤ n x
      · by_cases pos : (R x).Nonempty
        · have := (impaired hx big pos).2.1; omega
        · exact Or.inr (full x hx (not_nonempty_iff_eq_empty.mp pos))
      · exact Or.inl (by omega)
    have acc (x) (hx : x ∈ Aᶜ) :
        n x + (if x = v then 1 else 0) = 4 + (if n x = 8 then 4 else 0) + (if x = u then 1 else 0) := by
      by_cases xu : x = u
      · subst x; simp [ne,n5]
      by_cases xv : x = v
      · subst x; simp [ne.symm,n3]
      rcases opts x hx xu xv with h|h <;> simp [h,xu,xv]
    have count := sum_congr rfl acc
    simp only [sum_add_distrib,total,sum_ite_eq',hu,vh,if_true,sum_ite,sum_const,Nat.nsmul_eq_mul,
      small,mul_zero,add_zero] at count
    change 72 + 1 = 14 * 4 + F.card * 4 + 1 at count
    exact ⟨by omega,Or.inr ⟨u,hu,v,vh,uv,d6,v6,n5,n3,fun x hx xu xv => ⟨regular x hx xu xv,opts x hx xu xv⟩⟩⟩
  · have opts (x) (hx : x ∈ Aᶜ) : n x ≤ 4 ∨ n x = 8 := by
      by_cases big : 5 ≤ n x
      · have neg : ¬ (R x).Nonempty := fun h => mixed ⟨x,hx,big,h⟩
        exact Or.inr (full x hx (not_nonempty_iff_eq_empty.mp neg))
      · exact Or.inl (by omega)
    let r (x : V) := 4 + (if n x = 8 then 4 else 0)
    have bot (x) (hx : x ∈ Aᶜ) : n x ≤ r x := by
      rcases opts x hx with h|h <;> simp only [r] <;> split <;> omega
    have top (x) (hx : x ∈ Aᶜ) : 2 * r x ≤ 2 * n x + δ x := by
      have s := stable x hx; dsimp only [r,δ]
      split <;> omega
    have upper := sum_le_sum top
    have lower := sum_le_sum bot
    have value : (∑ x ∈ Aᶜ, r x) = 14*4 + F.card*4 := by
      simp only [r,sum_add_distrib,sum_ite,sum_const,Nat.nsmul_eq_mul,small,mul_zero,add_zero,F]
    simp only [← mul_sum,sum_add_distrib,budget,total,value] at upper lower
    have sharp (x) (hx : x ∈ Aᶜ) : n x = r x := by
      by_contra ne
      have h := sum_lt_sum bot ⟨x,hx,lt_of_le_of_ne (bot x hx) ne⟩
      rw [total,value] at h; omega
    refine ⟨by omega,Or.inl ?_⟩
    intro x hx
    have h := sharp x hx
    dsimp [r] at h; split at h <;> omega

/-- For an independent eight-vertex high side the other fourteen induce
eighteen edges. Either class of any bipartition of those fourteen counts each once. -/
private theorem low_side_sum (A S : Finset V) (ia : Independent G A) (sl : S ⊆ Aᶜ)
    (isS : Independent G S) (iw : Independent G (Aᶜ \ S))
    (score : (∑ x ∈ A, G.degree x) = 72) (mass : G.edgeFinset.card = 90) :
    (∑ x ∈ S, (mask G Aᶜ x).card) = 18 := by
  classical
  let W := Aᶜ \ S
  have parts : S ∪ W = Aᶜ := union_sdiff_of_subset sl
  have dis : Disjoint S W := disjoint_left.mpr fun x hx wx => (mem_sdiff.mp wx).2 hx
  have cross := internal_sum G Aᶜ A
  have row (x) (hx : x ∈ A) : (mask G Aᶜ x).card = G.degree x := by
    have sub : G.neighborFinset x ⊆ Aᶜ := fun y hy => mem_compl.mpr fun ay => ia x hx y ay ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  rw [sum_congr rfl row,score] at cross
  have split := sum_add_sum_compl A (fun x => G.degree x)
  rw [score,G.sum_degrees_eq_twice_card_edges,mass] at split
  have both (x : V) : (mask G A x).card + (mask G Aᶜ x).card = G.degree x := by
    rw [← mask_add G x _ _ disjoint_compl_right,union_compl]; simp [mask]
  have count := sum_congr (s₁ := Aᶜ) rfl (fun x _ => both x)
  rw [sum_add_distrib,cross] at count
  have zero {I : Finset V} (ii : Independent G I) {x} (hx : x ∈ I) : mask G I x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y h => ii x hx y (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have piece (x) : (mask G Aᶜ x).card = (mask G S x).card + (mask G W x).card := parts ▸ mask_add G x S W dis
  have f (x) (hx : x ∈ S) : (mask G Aᶜ x).card = (mask G W x).card := by rw [piece,zero isS hx]; simp
  have g (x) (hx : x ∈ W) : (mask G Aᶜ x).card = (mask G S x).card := by rw [piece,zero iw hx]; simp
  have cuts := sum_union (f := fun x => (mask G Aᶜ x).card) dis
  rw [parts,sum_congr rfl g,← internal_sum G S W,← sum_congr rfl f] at cuts
  omega

/-- Eight degree-nine vertices also suffice at mass ninety. In the ordinary
case, the cut induced on the low vertices by a high root has five active
vertices per side and eighteen edges. In the exceptional case the same
edge count contradicts the degrees modulo four. -/
theorem eight_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (eight : (univ.filter (fun x => G.degree x = 9)).card = 8) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let M (x : V) := mask G A x
  let R (x : V) := mask G Aᶜ x
  let F := Aᶜ.filter fun x => (M x).card = 8
  change A.card = 8 at eight
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have db (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun e => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap x; omega
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have score : (∑ x ∈ A, G.degree x) = 72 := by rw [sum_congr rfl da]; simp [eight]
  obtain ⟨fourF,shape⟩ := eight_masks_90 G sat order cap mass eight bad
  change F.card = 4 at fourF
  have rest (x : V) : (M x).card + (R x).card = G.degree x := by
    change (mask G A x).card + (mask G Aᶜ x).card = _
    rw [← mask_add G x _ _ disjoint_compl_right,union_compl]; simp [mask]
  have full {x} (hx : x ∈ F) : M x = A := eq_of_subset_of_card_le inter_subset_right
    (by rw [(show (M x).card = 8 from (mem_filter.mp hx).2),eight])
  have zero {x} (hx : x ∈ F) : (R x).card = 0 := by
    have r := rest x; rw [full hx,eight] at r; have := db x (mem_filter.mp hx).1; omega
  have rootLow {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia a ha x ax ((G.mem_neighborFinset _ _).mp hx)
  have incident {a x} (ha : a ∈ A) : a ∈ M x ↔ x ∈ G.neighborFinset a := by
    simp [M,mask,ha,G.adj_comm x a]
  have complementary {x y} (xy : G.Adj x y) (cx : (M x).card = 4) (cy : (M y).card = 4) :
      M x = A \ M y := by
    have dis := mask_disjoint G sat.prop A xy
    have sub : M x ⊆ A \ M y := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h => disjoint_left.mp dis hz h⟩
    apply eq_of_subset_of_card_le sub
    rw [card_sdiff_of_subset (show M y ⊆ A from inter_subset_right),eight,cy,cx]
  have bounded {x y} (xy : G.Adj x y) : (M x).card + (M y).card ≤ 8 := by
    have k := card_le_card (show M x ∪ M y ⊆ A from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop A xy),eight] at k
  rcases shape with ordinary|⟨u,hu,v,hv,uv,du,dv,n5,n3,regular⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    let S := G.neighborFinset a
    let W := Aᶜ \ S
    let P := S \ F
    have s9 : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans (da a ha)
    have fiveW : W.card = 5 := by rw [show W.card = Aᶜ.card - S.card from card_sdiff_of_subset (rootLow ha),card_compl,order,eight,s9]
    have fs : F ⊆ S := by intro x hx; apply (incident ha).mp; rw [full hx]; exact ha
    have p5 : P.card = 5 := by rw [show P.card = S.card - F.card from card_sdiff_of_subset fs,s9,fourF]
    have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
    have normal {x} (hx : x ∈ Aᶜ) (nf : x ∉ F) : (M x).card = 4 :=
      (ordinary x hx).resolve_right (fun h => nf (mem_filter.mpr ⟨hx,h⟩))
    have normP {x} (hx : x ∈ P) := normal (rootLow ha (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
    have normW {x} (hx : x ∈ W) := normal (mem_sdiff.mp hx).1 (fun f => (mem_sdiff.mp hx).2 (fs f))
    have iw : Independent G W := by
      intro x hx y hy xy
      have eq := complementary xy (normW hx) (normW hy)
      have ym : a ∉ M y := fun h => (mem_sdiff.mp hy).2 ((incident ha).mp h)
      have xm : a ∈ M x := eq ▸ mem_sdiff.mpr ⟨ha,ym⟩
      exact (mem_sdiff.mp hx).2 ((incident ha).mp xm)
    have ledger := low_side_sum G A S ia (rootLow ha) isS iw score mass
    change (∑ x ∈ S, (R x).card) = 18 at ledger
    have split := sum_sdiff fs (f := fun x => (R x).card)
    rw [sum_eq_zero (fun x hx => zero hx),add_zero,ledger] at split
    change (∑ x ∈ P, (R x).card) = 18 at split
    have maxR (x) (hx : x ∈ P) : (R x).card ≤ 4 := by
      have h := rest x; have := db x (rootLow ha (mem_sdiff.mp hx).1); have := normP hx; omega
    have minR (x) (hx : x ∈ P) : 2 ≤ (R x).card := by
      have others := sum_le_sum (s := P.erase x) (fun y hy => maxR y (mem_of_mem_erase hy))
      have tally := sum_erase_add P (fun y => (R y).card) hx
      simp only [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,p5] at others
      omega
    have existsFour : ∃ x ∈ P, (R x).card = 4 := by
      by_contra! none
      have h := sum_le_sum (s := P) (f := fun x => (R x).card) (g := fun _ => 3) (fun x hx => by have := maxR x hx; have := none x hx; omega)
      simp only [sum_const,Nat.nsmul_eq_mul,p5] at h
      omega
    obtain ⟨x,hx,rx⟩ := existsFour
    have into {z} (hz : z ∈ P) : R z ⊆ W := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun ys =>
      isS z (mem_sdiff.mp hz).1 y ys ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
    have uniform (z) (hz : z ∈ P) : M z = M x := by
      have meet : ¬ Disjoint (R x) (R z) := by
        intro dis
        have k := card_le_card (union_subset (into hx) (into hz))
        rw [card_union_of_disjoint dis,fiveW,rx] at k
        have := minR z hz; omega
      obtain ⟨y,xy,zy⟩ := not_disjoint_iff.mp meet
      have cy := normW (into hx xy)
      exact (complementary ((G.mem_neighborFinset _ _).mp (mem_inter.mp zy).1) (normP hz) cy).trans
        (complementary ((G.mem_neighborFinset _ _).mp (mem_inter.mp xy).1) (normP hx) cy).symm
    let H := A \ M x
    have h4 : H.card = 4 := by rw [show H.card = A.card - (M x).card from card_sdiff_of_subset inter_subset_right,eight,normP hx]
    have deny {j z} (jh : j ∈ H) (zp : z ∈ P) : ¬ G.Adj j z := by
      intro edge
      have mem : j ∈ M z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,(mem_sdiff.mp jh).1⟩
      exact (mem_sdiff.mp jh).2 (uniform z zp ▸ mem)
    have ind : Independent G (H ∪ P) := by
      intro i hi j hj ij
      rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
      · exact ia i (mem_sdiff.mp h).1 j (mem_sdiff.mp k).1 ij
      · exact deny h k ij
      · exact deny k h ij.symm
      · exact isS i (mem_sdiff.mp h).1 j (mem_sdiff.mp k).1 ij
    have dis : Disjoint H P := disjoint_left.mpr fun z hh hp =>
      (mem_compl.mp (rootLow ha (mem_sdiff.mp hp).1)) (mem_sdiff.mp hh).1
    have dsum := sum_congr (s₁ := P) rfl fun z hz => show 4 + (R z).card = G.degree z by
      simpa only [normP hz] using rest z
    rw [sum_add_distrib,sum_const,p5,Nat.nsmul_eq_mul,split] at dsum
    have cut := independent_identity G _ ind
    rw [sum_union dis,sum_congr rfl (fun z (hz : z ∈ H) => da z (mem_sdiff.mp hz).1),sum_const,h4,Nat.nsmul_eq_mul,mass] at cut
    exact bad ⟨fun z => decide (z ∈ H ∪ P),by omega⟩
  · change (M u).card = 5 at n5
    change (M v).card = 3 at n3
    obtain ⟨a,am⟩ := card_pos.mp (show 0 < (M v).card by omega)
    have ha := (mem_inter.mp am).2
    let S := G.neighborFinset a
    let W := Aᶜ \ S
    have vs : v ∈ S := (incident ha).mp am
    have us : u ∉ S := fun h => disjoint_left.mp (mask_disjoint G sat.prop A uv) ((incident ha).mpr h) am
    have only : R u = {v} := by
      have inside : v ∈ R u := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,hv⟩
      have k := rest u
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr inside)
      simp only [card_singleton]; omega
    have iw : Independent G W := by
      intro x hx y hy xy
      have noV {z} (hz : z ∈ W) : z ≠ v := fun e => (mem_sdiff.mp hz).2 (e ▸ vs)
      have noU {z w} (hz : z ∈ W) (hw : w ∈ W) (zw : G.Adj z w) : z ≠ u := by
        rintro rfl
        have mem : w ∈ R z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,(mem_sdiff.mp hw).1⟩
        rw [only,mem_singleton] at mem; exact noV hw mem
      have ox := (regular x (mem_sdiff.mp hx).1 (noU hx hy xy) (noV hx)).2
      have oy := (regular y (mem_sdiff.mp hy).1 (noU hy hx xy.symm) (noV hy)).2
      change (M x).card = 4 ∨ (M x).card = 8 at ox
      change (M y).card = 4 ∨ (M y).card = 8 at oy
      have b := bounded xy
      have eq := complementary xy (by omega) (by omega)
      have ym : a ∉ M y := fun h => (mem_sdiff.mp hy).2 ((incident ha).mp h)
      have xm : a ∈ M x := eq ▸ mem_sdiff.mpr ⟨ha,ym⟩
      exact (mem_sdiff.mp hx).2 ((incident ha).mp xm)
    have ledger := low_side_sum G A S ia (rootLow ha)
      (fun x hx y hy => neighbor_independent G sat.prop a x y hx hy) iw score mass
    change (∑ x ∈ S, (R x).card) = 18 at ledger
    have rv := rest v
    have row (x) (hx : x ∈ S.erase v) : (R x).card = if (M x).card = 4 then 4 else 0 := by
      have h := regular x (rootLow ha (mem_erase.mp hx).2) (fun e => us (e ▸ (mem_erase.mp hx).2)) (mem_erase.mp hx).1
      change G.degree x = 8 ∧ ((M x).card = 4 ∨ (M x).card = 8) at h
      have d := rest x
      split <;> omega
    have s := sum_erase_add S (fun x => (R x).card) vs
    rw [sum_congr rfl row,ledger] at s
    simp only [sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero] at s
    omega

/-- With seven high vertices the three-plus-four twin partition leaves just two
low vertices outside both neighborhoods. Adding both to the high side cuts enough edges. -/
theorem seven_nines_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 7 at seven
  let δ (x : V) := 8 - G.degree x
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have slack := (frontier_90 G sat.prop order cap mass bad).2.2
  change (∑ x ∈ Aᶜ, δ x) + 4 = A.card at slack
  have budget : (∑ x ∈ Aᶜ, δ x) = 3 := by omega
  have lo (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  let twins (v : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset v

  have root {v} (hv : v ∈ A) := high_root_small_deficit G sat order mass.le bad A 3 (by omega) (by omega) (by omega) (by omega) ia da lo budget v hv
  obtain ⟨a,ha,b,ba,x3,y4,all⟩ := split_seven G A seven (fun hv => (root hv).1)
  change twins a ∪ twins b = A at all
  change (twins a).card = 3 at x3
  change (twins b).card = 4 at y4
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have dif : T ≠ S := by
    intro eq
    have z : twins b = twins a := by simp only [twins,show G.neighborFinset b = G.neighborFinset a from eq]
    rw [z,x3] at y4; contradiction
  have h5 : (S ∩ T).card = 5 := by
    have upper := (root ha).2.2.1 b ba dif
    change (T ∩ S).card ≤ 5 at upper
    have weight : 69 ≤ ∑ x ∈ S, G.degree x := (root ha).2.1
    have ds : Disjoint S (twins b) := disjoint_left.mpr fun _ sx ux => ia a ha _ (mem_filter.mp ux).1 ((G.mem_neighborFinset _ _).mp sx)
    have h := transfer G S (twins b) ds (fun x hx y hy => neighbor_independent G sat.prop a x y hx hy)
      (fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have row (x) (hx : x ∈ twins b) : (mask G S x).card = (T ∩ S).card := by rw [mask,(mem_filter.mp hx).2]
    rw [sum_congr rfl row,sum_congr rfl (fun x (hx : x ∈ twins b) => (da x).mp (mem_filter.mp hx).1),mass] at h
    simp only [sum_const,Nat.nsmul_eq_mul,y4] at h
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ twins b)) := by by_contra! yes; exact bad ⟨_,yes⟩
    rw [inter_comm]; omega
  have low {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v hv x ax ((G.mem_neighborFinset _ _).mp hx)
  have nineS : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nineT : T.card = 9 := (G.card_neighborFinset_eq_degree b).trans ((da b).mp ba)
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  let U := Aᶜ \ (S ∪ T)
  have both : S ∪ T ⊆ Aᶜ := union_subset (low ha) (low ba)
  have two : U.card = 2 := by
    have h := card_union_add_card_inter S T
    have z := card_sdiff_of_subset both
    change U.card = _ at z
    rw [card_compl,order,seven] at z; omega
  have noHigh {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ := by
    intro x adj
    refine mem_compl.mpr fun ax => (mem_sdiff.mp hu).2 ?_
    rw [← all] at ax
    have xu : u ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
    rcases mem_union.mp ax with h|h
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_left _ xu
    · rw [(mem_filter.mp h).2] at xu; exact mem_union_right _ xu
  have counts := high_side_balance G A U ia sdiff_subset noHigh (fun x hx => (da x).mp hx)
    (fun x ux => lo x (mem_sdiff.mp ux).1) bad
  change A.card*9 + U.card*8 + 18 ≤ G.edgeFinset.card + (∑ x ∈ U, (mask G U x).card) + ∑ x ∈ U, δ x at counts
  have dpart := sum_sdiff (show U ⊆ Aᶜ from sdiff_subset) (f := δ)
  rw [budget] at dpart
  have each (x) (hx : x ∈ U) : (mask G U x).card ≤ 1 := by
    have sub : mask G U x ⊆ U.erase x := fun z hz => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).ne.symm,(mem_inter.mp hz).2⟩
    have h := card_le_card sub
    rwa [card_erase_of_mem hx,two] at h
  have internal := sum_le_sum each
  simp only [sum_const,Nat.nsmul_eq_mul,two] at internal
  omega

/-- Every maximal triangle-free graph on twenty-two vertices of maximum
degree at most nine and exactly ninety edges admits the desired cut. -/
theorem maximal_degree_nine_90 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 90) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter fun x => G.degree x = 9
  obtain ⟨lo,hi,_⟩ := remaining_nines_90 G sat order cap mass bad
  change 6 ≤ A.card at lo
  change A.card ≤ 8 at hi
  rcases (show A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with h|h|h
  · exact bad (six_nines_90 G sat order cap mass h)
  · exact bad (seven_nines_90 G sat order cap mass h)
  · exact bad (eight_nines_90 G sat order cap mass h)

/-- The seventeen-deletion bound for arbitrary triangle-free graphs on twenty-two
vertices of maximum degree at most nine and at least 90 edges. -/
theorem degree_nine_from_90 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (edges : 90 ≤ G.edgeFinset.card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases many : 91 ≤ G.edgeFinset.card
  · exact degree_nine_from_91 G ht order cap many
  have mass : G.edgeFinset.card = 90 := by omega
  by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  · exact maximal_degree_nine_90 G sat order cap mass
  exact nonsaturated_step_from_87 G ht order cap (by omega) sat
    (fun H tri hc added => degree_nine_from_91 H tri order hc (by omega))

/-- At 89 edges every degree-nine vertex in a failure has a neighbor of
degree at most seven. Between three and seven vertices have degree nine. -/
theorem frontier_89 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    3 ≤ A.card ∧ A.card ≤ 7 ∧ (∑ x ∈ Aᶜ, (8 - G.degree x)) + 2 = A.card ∧
      ∀ a ∈ A, ∃ x ∈ G.neighborFinset a, G.degree x ≤ 7 := by
  classical
  intro A
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have h := deficit_identity G order cap
  change (∑ x ∈ Aᶜ, (8 - G.degree x)) + 2 * G.edgeFinset.card = 176 + A.card at h
  have cut := independent_identity G A ia
  rw [sum_congr rfl da,sum_const,Nat.nsmul_eq_mul,mass] at cut
  have fail : 34 < lossOn G univ (fun x => decide (x ∈ A)) := by by_contra! yes; exact bad ⟨_,yes⟩
  have weak (a) (ha : a ∈ A) : ∃ x ∈ G.neighborFinset a, G.degree x ≤ 7 := by
    by_contra! eight
    let S := G.neighborFinset a
    have z := independent_identity G S (fun x hx y hy => neighbor_independent G ht a x y hx hy)
    have k := sum_le_sum (s := S) (f := fun _ => 8) (g := fun x => G.degree x) (fun x hx => Nat.succ_le_of_lt (eight x hx))
    have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans (da a ha)
    rw [sum_const,nine,Nat.nsmul_eq_mul] at k
    exact bad ⟨fun x => decide (x ∈ S),by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x,hx,dx⟩ := weak a ha
  have low : x ∈ Aᶜ := mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp hx)
  have d := single_le_sum (f := fun y => 8 - G.degree y) (fun _ _ => Nat.zero_le _) low
  exact ⟨by omega,by omega,by omega,weak⟩

private theorem ten_residual_impossible (S T : Finset V) (nine : S.card = 9) (ten : T.card = 10)
    (profile : ∀ x ∈ T, (mask G S x).card = 4 ∨ (mask G S x).card = 5)
    (degree : ∀ x ∈ T, (mask G S x).card + (mask G T x).card = 8)
    (incidence : (∑ x ∈ T, (mask G S x).card) = 44)
    (edges : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y ↔ Disjoint (mask G S x) (mask G S y)) : False := by
  classical
  let M := mask G S
  let R := mask G T
  let X := T.filter fun x => (M x).card = 5
  let Y := T \ X
  have xt : X ⊆ T := filter_subset _ _
  have yt : Y ⊆ T := sdiff_subset
  have cx {x} (hx : x ∈ X) : (M x).card = 5 := (mem_filter.mp hx).2
  have cy {y} (hy : y ∈ Y) : (M y).card = 4 := (profile y (yt hy)).resolve_right
    (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨yt hy,h⟩))
  have x4 : X.card = 4 := by
    have row (x) (hx : x ∈ T) : (M x).card = 4 + (if (M x).card = 5 then 1 else 0) := by
      rcases profile x hx with h|h <;> change (M x).card = _ at h <;> simp [h]
    have k := sum_congr rfl row
    change (∑ x ∈ T, (M x).card) = 44 at incidence
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,ten,incidence,sum_boole,Nat.cast_id] at k
    change 44 = 10*4 + X.card at k; omega
  have y6 : Y.card = 6 := by rw [show Y.card = T.card - X.card from card_sdiff_of_subset xt,ten,x4]
  have rx {x} (hx : x ∈ X) : (R x).card = 3 := by have d := degree x (xt hx); change (M x).card + (R x).card = 8 at d; rw [cx hx] at d; omega
  have ry {y} (hy : y ∈ Y) : (R y).card = 4 := by have d := degree y (yt hy); change (M y).card + (R y).card = 8 at d; rw [cy hy] at d; omega
  have into {x} (hx : x ∈ X) : R x ⊆ Y := by
    intro y hy
    have hyt := (mem_inter.mp hy).2
    refine mem_sdiff.mpr ⟨hyt,fun hxy => ?_⟩
    have dis := (edges x (xt hx) y hyt).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have k := card_le_card (show M x ∪ M y ⊆ S from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,cx hx,cx hxy,nine] at k; omega
  have side {x y} (hx : x ∈ X) (hy : y ∈ R x) : M y = S \ M x := by
    have iy := into hx hy
    have dis := (edges x (xt hx) y (yt iy)).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    apply eq_of_subset_of_card_le (fun z zy => mem_sdiff.mpr ⟨(mem_inter.mp zy).2,fun zx => disjoint_left.mp dis zx zy⟩)
    change (S \ M x).card ≤ (M y).card
    rw [card_sdiff_of_subset (show M x ⊆ S from inter_subset_right),nine,cx hx,cy iy]
  have same {x z} (hx : x ∈ X) (hz : z ∈ X) (eq : M x = M z) : R x = R z := by
    ext y
    by_cases t : y ∈ T
    · simp only [R,mask,mem_inter,G.mem_neighborFinset,t,and_true]
      rw [edges x (xt hx) y t,edges z (xt hz) y t]
      change Disjoint (M x) (M y) ↔ Disjoint (M z) (M y)
      rw [eq]
    · simp [R,mask,t]
  have separate {x z} (hx : x ∈ X) (hz : z ∈ X) (diff : R x ≠ R z) : Disjoint (R x) (R z) := by
    apply Finset.disjoint_left.mpr; intro y h k
    have e : S \ M x = S \ M z := (side hx h).symm.trans (side hz k)
    have e' := congrArg (fun K : Finset V => S \ K) e
    simp only [Finset.sdiff_sdiff_eq_self (show M x ⊆ S from inter_subset_right),Finset.sdiff_sdiff_eq_self (show M z ⊆ S from inter_subset_right)] at e'
    exact diff (same hx hz e')
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  let P := R x
  let Q := Y \ P
  have p3 : P.card = 3 := rx hx
  have ps : P ⊆ Y := into hx
  have q3 : Q.card = 3 := by rw [show Q.card = Y.card - P.card from card_sdiff_of_subset ps,y6,p3]
  have rev {x y} (yx : y ∈ R x) (tx : x ∈ T) : x ∈ R y :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp yx).1).symm,tx⟩
  by_cases uniform : ∀ z ∈ X, R z = P
  · have used {y} (py : y ∈ P) : R y = X := by
      symm
      apply eq_of_subset_of_card_le (fun z hz => rev (show y ∈ R z from uniform z hz ▸ py) (xt hz))
      rw [x4,ry (ps py)]
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Q.card by omega)
    have yq := (mem_sdiff.mp hq).1
    have sub : R q ⊆ Q := by
      intro w hw
      have qw := rev hw (yt yq)
      have wT := (mem_inter.mp hw).2
      have wY : w ∈ Y := mem_sdiff.mpr ⟨wT,fun wx => (mem_sdiff.mp hq).2 (uniform w wx ▸ qw)⟩
      exact mem_sdiff.mpr ⟨wY,fun wp => (mem_sdiff.mp yq).2 (used wp ▸ qw)⟩
    have k := card_le_card sub; rw [ry yq,q3] at k; omega
  · push Not at uniform
    obtain ⟨z,hz,ne⟩ := uniform
    have eqQ : R z = Q := by
      have dis := separate hz hx ne
      apply eq_of_subset_of_card_le (fun y hy => mem_sdiff.mpr ⟨into hz hy,fun yp => disjoint_left.mp dis hy yp⟩)
      rw [q3,rx hz]
    have join : P ∪ Q = Y := union_sdiff_of_subset ps
    have sep : Disjoint P Q := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have qy : Q ⊆ Y := sdiff_subset
    have inside {u v} (uy : u ∈ Y) (vy : v ∈ Y) (eq : M u = M v) : ¬ G.Adj u v := by
      intro e
      have dis := (edges u (yt uy) v (yt vy)).mp e
      change Disjoint (M u) (M v) at dis; rw [eq] at dis
      have card := cy vy; rw [disjoint_self.mp dis] at card; change 0 = 4 at card; omega
    have ip : Independent G P := fun u up v vp => inside (ps up) (ps vp) ((side hx up).trans (side hx vp).symm)
    have sq {y} (qy' : y ∈ Q) : M y = S \ M z := side hz (eqQ ▸ qy')
    have iq : Independent G Q := fun u uq v vq => inside (qy uq) (qy vq) ((sq uq).trans (sq vq).symm)
    have cross (u) (up : u ∈ P) (v) (vq : v ∈ Q) :
        G.Adj u v ↔ Disjoint (S \ M x) (S \ M z) := by
      rw [edges u (yt (ps up)) v (yt (qy vq))]
      change Disjoint (M u) (M v) ↔ _
      rw [side hx up,sq vq]
    have xy : (∑ y ∈ Y, (mask G X y).card) = 12 := by
      rw [internal_sum G Y X]
      have row (w) (hw : w ∈ X) : mask G Y w = R w := by
        apply Subset.antisymm (fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1,yt (mem_inter.mp hv).2⟩)
        intro v hv; exact mem_inter.mpr ⟨(mem_inter.mp hv).1,into hw hv⟩
      rw [sum_congr rfl (fun w hw => (congrArg Finset.card (row w hw)).trans (rx hw)),sum_const,x4,Nat.nsmul_eq_mul]
    have split : X ∪ Y = T := union_sdiff_of_subset xt
    have disXY : Disjoint X Y := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have sum := sum_congr (s₁ := Y) rfl fun y hy => show (mask G X y).card + (mask G Y y).card = 4 by
      rw [← mask_add G y X Y disXY,split,← ry hy]
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,y6,xy] at sum
    let D := Disjoint (S \ M x) (S \ M z)
    let val := if D then 3 else 0
    have rows {I J : Finset V} (ij : I ∪ J = Y) (ii : Independent G I) (j3 : J.card = 3)
        (between : ∀ i ∈ I, ∀ j ∈ J, G.Adj i j ↔ D) {i} (hi : i ∈ I) :
        (mask G Y i).card = val := by
      by_cases yes : D
      · have eq : mask G Y i = J := by
          ext y
          simp only [mask,mem_inter,G.mem_neighborFinset]
          constructor
          · rintro ⟨adj,yy⟩; rw [← ij] at yy
            exact (mem_union.mp yy).resolve_left (fun yi => ii i hi y yi adj)
          · intro yj
            exact ⟨(between i hi y yj).mpr yes,ij ▸ mem_union_right _ yj⟩
        simp [val,yes,eq,j3]
      · have empty : mask G Y i = ∅ := eq_empty_iff_forall_notMem.mpr fun y my => by
          obtain ⟨ng,yy⟩ := mem_inter.mp my; rw [← ij] at yy
          have adj := (G.mem_neighborFinset _ _).mp ng
          exact (mem_union.mp yy).elim (fun yi => ii i hi y yi adj) (fun yj => yes ((between i hi y yj).mp adj))
        simp [val,yes,empty]
    have constant (y) (hy : y ∈ Y) : (mask G Y y).card = val := by
      rw [← join] at hy
      rcases mem_union.mp hy with py|qy'
      · exact rows join ip q3 cross py
      · exact rows ((union_comm _ _).trans join) iq p3 (fun i hi j hj => (G.adj_comm i j).trans (cross j hj i hi)) qy'
    rw [sum_congr rfl constant,sum_const,y6,Nat.nsmul_eq_mul] at sum
    dsimp [val] at sum; split at sum <;> omega

/-- Three degree-nine vertices at mass 89 force a repeated neighborhood.
The ten remaining vertices would have four attachments of size five and
six of size four, with adjacency determined by disjointness. These counts
cannot realize degree eight at all ten vertices. -/
theorem three_nines_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (three : (univ.filter (fun x => G.degree x = 9)).card = 3) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 3 at three
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  obtain ⟨_,_,budget,weak⟩ := frontier_89 G sat.prop order cap mass bad
  change (∑ x ∈ Aᶜ, (8-G.degree x)) + 2 = A.card at budget
  obtain ⟨e,de,db⟩ := one_defect G A da cap (by omega)
  have regular (x) (ne : x ≠ e) : 8 ≤ G.degree x := by
    by_cases hx : x ∈ A
    · rw [(da x).mp hx]; decide
    · rw [db x (mem_compl.mpr hx) ne]
  have low {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun x sx => mem_compl.mpr fun ax =>
    ia a ha x ax ((G.mem_neighborFinset _ _).mp sx)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let S := G.neighborFinset a
  let T := Sᶜ \ A
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have sub : A ⊆ Sᶜ := fun x hx => mem_compl.mpr fun sx => (mem_compl.mp (low ha sx)) hx
  have ten : T.card = 10 := by rw [show T.card = Sᶜ.card - A.card from card_sdiff_of_subset sub,card_compl,order,nine,three]
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have root := exceptional_root G sat order (by omega) bad e a de regular ((da a).mp ha)
    (fun x hx ne => db x (low ha hx) ne)
  have cs := root.1
  rw [high_twins_eq G ia da ha] at cs
  have all : A.filter (fun x => G.neighborFinset x = S) = A :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [three]; exact cs)
  have same {x} (hx : x ∈ A) : G.neighborFinset x = S :=
    (mem_filter.mp (show x ∈ A.filter (fun y => G.neighborFinset y = S) from by rw [all]; exact hx)).2
  have es : e ∈ S := by
    obtain ⟨v,vs,dv⟩ := weak a ha
    by_contra no
    have d := db v (low ha vs) (fun ve => no (ve ▸ vs)); omega
  have dt {x} (tx : x ∈ T) : G.degree x = 8 :=
    db x (mem_compl.mpr (mem_sdiff.mp tx).2) (fun eq => (mem_compl.mp (mem_sdiff.mp tx).1) (eq ▸ es))
  have score : (∑ x ∈ S, G.degree x) = 71 := by
    have h := sum_erase_add S (fun x => G.degree x) es
    have row (x) (hx : x ∈ S.erase e) : G.degree x = 8 := db x (low ha (mem_erase.mp hx).2) (mem_erase.mp hx).1
    rw [sum_congr rfl row,sum_const,card_erase_of_mem es,nine,de,Nat.nsmul_eq_mul] at h; omega
  have near (x) (tx : x ∈ T) : 4 ≤ (mask G S x).card := by
    have dis : Disjoint S {x} := disjoint_singleton_right.mpr (mem_compl.mp (mem_sdiff.mp tx).1)
    have eq := transfer G S {x} dis ind (fun y hy z hz => by
      simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    have failure : 34 < lossOn G univ (fun y => decide (y ∈ S ∪ {x})) := by by_contra! yes; exact bad ⟨_,yes⟩
    rw [score,sum_singleton,sum_singleton,dt tx,mass] at eq; omega
  have profile (x) (tx : x ∈ T) : (mask G S x).card = 4 ∨ (mask G S x).card = 5 := by
    have dif : G.neighborFinset x ≠ S := fun h => by
      have := congrArg Finset.card h; rw [G.card_neighborFinset_eq_degree,nine,dt tx] at this; contradiction
    have hi := root.2.2 x (mem_sdiff.mp tx).1 dif
    change (mask G S x).card ≤ 5 at hi
    have := near x tx; omega
  have part (x) (hx : x ∈ T) : G.neighborFinset x ⊆ S ∪ T := by
    intro y hy; by_cases ys : y ∈ S
    · exact mem_union_left _ ys
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ys,fun ya => ?_⟩)
      have rev := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm
      rw [same ya] at rev; exact mem_compl.mp (mem_sdiff.mp hx).1 rev
  have degrees (x) (hx : x ∈ T) : (mask G S x).card + (mask G T x).card = 8 := by
    have dis : Disjoint S T := disjoint_left.mpr fun _ sy ty => (mem_compl.mp (mem_sdiff.mp ty).1) sy
    rw [← mask_add G x S T dis]
    simp [mask,inter_eq_left.mpr (part x hx),dt hx]
  have F (x) (hx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have outside : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x hx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr outside]
  have total := internal_sum G Sᶜ S
  rw [sum_congr rfl F,score] at total
  have split := sum_sdiff sub (f := fun x => (mask G S x).card)
  have high (x) (ax : x ∈ A) : (mask G S x).card = 9 := by simp [mask,same ax,nine]
  rw [sum_congr rfl high,sum_const,three,Nat.nsmul_eq_mul,total] at split
  change (∑ x ∈ T, (mask G S x).card) + 3*9 = 71 at split
  exact ten_residual_impossible G S T nine ten profile degrees (by omega)
    (fun x tx y ty => residual_disjoint_iff G sat S T nine near part tx ty)

/-- Four and five high vertices are both excluded at mass 89. The size of
each high twin class is at least three and at most four. When only two units
of degree deficit are available the upper bound sharpens to three. -/
theorem four_five_nines_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (count : (univ.filter (fun x => G.degree x = 9)).card = 4 ∨
      (univ.filter (fun x => G.degree x = 9)).card = 5) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 4 ∨ A.card = 5 at count
  let D := A.card - 2
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have lo (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  have budget := (frontier_89 G sat.prop order cap mass bad).2.2.1
  change (∑ x ∈ Aᶜ, (8-G.degree x)) + 2 = A.card at budget
  have root {a} (ha : a ∈ A) := high_root_small_deficit G sat order (by omega) bad A D
    (by dsimp [D]; omega) (by dsimp [D]; omega) (by dsimp [D]; omega) (by omega) ia da lo (by dsimp [D]; omega) a ha
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let C := A.filter fun x => G.neighborFinset x = G.neighborFinset a
  have same {x} (hx : x ∈ A) : G.neighborFinset x = G.neighborFinset a := one_class G
    (show A.card ≤ 5 by omega) (fun b hb => (root hb).1.1) ha hx
  have all : C = A := filter_true_of_mem (fun x hx => same hx)
  have c4 : C.card ≤ 4 := (root ha).1.2
  have c3 : D ≤ 2 → C.card ≤ 3 := (root ha).2.2.2 (by omega)
  rw [all] at c4 c3
  dsimp [D] at c3; omega

/-- Only six or seven high vertices can remain at mass 89 in a maximal graph. -/
theorem remaining_nines_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    (A.card = 6 ∨ A.card = 7) ∧ (∑ x ∈ Aᶜ, (8-G.degree x)) + 2 = A.card := by
  classical
  intro A
  obtain ⟨lo,hi,d,_⟩ := frontier_89 G sat.prop order cap mass bad
  change 3 ≤ A.card at lo
  change A.card ≤ 7 at hi
  have no3 : A.card ≠ 3 := fun h => bad (three_nines_89 G sat order cap mass h)
  have no45 : ¬ (A.card = 4 ∨ A.card = 5) := fun h => bad (four_five_nines_89 G sat order cap mass h)
  exact ⟨by omega,d⟩

/-- At 89 edges the cut exists unless the number of degree-nine vertices is six or seven.
The graph need not be maximal triangle-free. -/
theorem degree_nine_89_except_six_seven (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (six : (univ.filter (fun x => G.degree x = 9)).card ≠ 6)
    (seven : (univ.filter (fun x => G.degree x = 9)).card ≠ 7) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  · change ∃ c : V → Bool, lossOn G univ c ≤ 34
    by_contra bad
    exact (remaining_nines_89 G sat order cap mass bad).1.elim six seven
  exact nonsaturated_step_from_87 G ht order cap (by omega) sat
    (fun H tri hc added => degree_nine_from_90 H tri order hc (by omega))


/-- At 89 edges, six degree-nine vertices suffice for the seventeen-deletion bound. -/
theorem six_nines_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card = 6 at six
  let δ (x : V) := 8-G.degree x
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia := (obstruction_profile G sat.prop order cap bad).1
  change Independent G A at ia
  have budget := (frontier_89 G sat.prop order cap mass bad).2.2.1
  change (∑ x ∈ Aᶜ, δ x) + 2 = A.card at budget
  have low (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have ne := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  let twins (v : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset v
  obtain ⟨a,ha,b,hb,cx,cy,whole,tmin,tmax,_⟩ := two_triples G sat order (Or.inr mass) bad A six ia da low 4 (by change (∑ x ∈ Aᶜ, δ x) = 4; omega) (by omega)
  let X := twins a
  let Y := twins b
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  let F := S ∩ T
  let P := S \ T
  let Q := T \ S
  let U := Aᶜ \ (S ∪ T)
  change X.card = 3 at cx
  change Y.card = 3 at cy
  change X ∪ Y = A at whole
  change 4 ≤ F.card at tmin
  change F.card ≤ 5 at tmax
  have ns := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nt := (G.card_neighborFinset_eq_degree b).trans ((da b).mp hb)
  change S.card = 9 at ns
  change T.card = 9 at nt
  have lowN {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v hv x ax ((G.mem_neighborFinset _ _).mp hx)
  have sl : S ⊆ Aᶜ := lowN ha
  have tl : T ⊆ Aᶜ := lowN hb
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have dif : S ≠ T := by intro eq; change (S ∩ T).card ≤ 5 at tmax; rw [eq,inter_self,nt] at tmax; contradiction
  have xa : X ⊆ A := filter_subset _ _
  have ya : Y ⊆ A := filter_subset _ _
  have sx (z) (hx : z ∈ X) : G.neighborFinset z = S := (mem_filter.mp hx).2
  have ty (z) (hy : z ∈ Y) : G.neighborFinset z = T := (mem_filter.mp hy).2
  obtain ⟨rp,rq,rf,ru⟩ := class_rows G whole dif sl tl indS indT xa ya sx ty
  rw [cx] at rp
  rw [cy] at rq
  rw [six] at rf
  change ∀ x ∈ P, G.degree x = 3 + (mask G Q x).card + (mask G U x).card at rp
  change ∀ x ∈ Q, G.degree x = 3 + (mask G P x).card + (mask G U x).card at rq
  change ∀ x ∈ F, G.degree x = 6 + (mask G U x).card at rf
  change ∀ x ∈ U, G.degree x = (mask G F x).card + (mask G P x).card + (mask G Q x).card + (mask G U x).card at ru
  have noHigh {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ := by
    intro v vu; refine mem_compl.mpr fun av => (mem_sdiff.mp hu).2 ?_
    have uv := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vu).symm
    rw [← whole] at av; rcases mem_union.mp av with vx|vy
    · rw [sx v vx] at uv; exact mem_union_left _ uv
    · rw [ty v vy] at uv; exact mem_union_right _ uv
  have ledger (R : Finset V) (rl : R ⊆ Aᶜ) : (∑ x ∈ R, G.degree x) + (∑ x ∈ R, δ x) = R.card*8 := by
    rw [← sum_add_distrib]
    have eq (x) (hx : x ∈ R) : G.degree x + δ x = 8 := by have := low x (rl hx); dsimp [δ]; omega
    rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul]
  have charge (R K : Finset V) (sub : R ⊆ K) : (∑ x ∈ R, δ x) ≤ ∑ x ∈ K, δ x :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have sw (I J : Finset V) (sep : Disjoint I J) (ii : Independent G I) (ij : Independent G J) :
      (∑ x ∈ I, G.degree x) + (∑ x ∈ J, G.degree x) ≤ 71 + 2*∑ x ∈ J, (mask G I x).card := by
    have h := transfer G I J sep ii ij
    have f : 34 < lossOn G univ (fun x => decide (x ∈ I ∪ J)) := by by_contra! yes; exact bad ⟨_,yes⟩
    omega
  have Fp : F ∪ P = S := by ext; simp [F,P]; tauto
  have Fq : F ∪ Q = T := by ext; simp [F,Q]; tauto
  have dp : Disjoint F P := disjoint_left.mpr fun _ f p => (mem_sdiff.mp p).2 (mem_inter.mp f).2
  have dq : Disjoint F Q := disjoint_left.mpr fun _ f q => (mem_sdiff.mp q).2 (mem_inter.mp f).1
  have ms (v) : (mask G S v).card = (mask G F v).card + (mask G P v).card :=
    Fp ▸ mask_add G v F P dp
  have mt (v) : (mask G T v).card = (mask G F v).card + (mask G Q v).card :=
    Fq ▸ mask_add G v F Q dq
  have psize := card_union_of_disjoint dp
  have qsize := card_union_of_disjoint dq
  rw [Fp,ns] at psize
  rw [Fq,nt] at qsize
  have ucount := card_sdiff_of_subset (union_subset sl tl)
  change U.card = _ at ucount
  rw [card_compl,order,six] at ucount
  have uncount := card_union_add_card_inter S T
  change _ + F.card = _ at uncount
  have uS {u} (hu : u ∈ U) : u ∉ S := fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h)
  have uT {u} (hu : u ∈ U) : u ∉ T := fun h => (mem_sdiff.mp hu).2 (mem_union_right _ h)
  have ul : U ⊆ Aᶜ := sdiff_subset
  by_cases four : F.card = 4
  · have two : U.card = 2 := by omega
    have overlap : (T ∩ S).card = 4 := by rw [inter_comm]; exact four
    have switch (I Z : Finset V) (il : I ⊆ Aᶜ) (ii : Independent G I) (ni : I.card = 9)
        (za : Z ⊆ A) (z3 : Z.card = 3) (nz : ∀ z ∈ Z, (mask G I z).card = 4) :
        (∑ i ∈ I, G.degree i) = 68 ∧ (∀ v ∈ Aᶜ \ I, G.degree v = 8) ∧
        ∀ u ∈ U, u ∉ I → 4 ≤ (mask G I u).card := by
      have sep : Disjoint I Z := disjoint_left.mpr fun _ i z => (mem_compl.mp (il i)) (za z)
      have iz : Independent G Z := fun v hv w hw => ia v (za hv) w (za hw)
      have dz (z) (hz : z ∈ Z) := (da z).mp (za hz)
      have h := sw I Z sep ii iz
      rw [sum_congr rfl dz,sum_congr rfl nz] at h
      simp only [sum_const,z3,Nat.nsmul_eq_mul] at h
      have score := ledger I il
      rw [ni] at score
      have split := sum_sdiff il (f := δ)
      have reg (v) (hv : v ∈ Aᶜ \ I) : G.degree v = 8 := by
        have z := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) hv
        change 8 - G.degree v ≤ _ at z; have := low v (mem_sdiff.mp hv).1; omega
      refine ⟨by omega,reg,?_⟩
      intro u hu ui
      have du := reg u (mem_sdiff.mpr ⟨ul hu,ui⟩)
      have uz : u ∉ Z := fun h => mem_compl.mp (ul hu) (za h)
      have ij : Independent G (insert u Z) := by
        intro i hi j hj; rcases mem_insert.mp hi with ih|ih <;> rcases mem_insert.mp hj with jh|jh
        · subst i; subst j; exact G.loopless.irrefl _
        · subst i; exact fun e => mem_compl.mp (noHigh hu ((G.mem_neighborFinset _ _).mpr e)) (za jh)
        · subst j; exact fun e => mem_compl.mp (noHigh hu ((G.mem_neighborFinset _ _).mpr e.symm)) (za ih)
        · exact iz _ ih _ jh
      have dd : Disjoint I (insert u Z) := disjoint_left.mpr fun _ i h =>
        (mem_insert.mp h).elim (fun eq => ui (eq ▸ i)) (fun z => disjoint_left.mp sep i z)
      have bound := sw I (insert u Z) dd ii ij
      rw [sum_insert uz,sum_insert uz,sum_congr rfl dz,sum_congr rfl nz,du] at bound
      simp only [sum_const,z3,Nat.nsmul_eq_mul] at bound; omega
    obtain ⟨wS,regS,nearS⟩ := switch S Y sl indS ns ya cy (fun z hz => by rw [mask,ty z hz,overlap])
    obtain ⟨_,regT,nearT⟩ := switch T X tl indT nt xa cx (fun z hz => by rw [mask,sx z hz]; exact four)
    have dP (x) (hx : x ∈ P) := regT x (mem_sdiff.mpr ⟨sl (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
    have dQ (x) (hx : x ∈ Q) := regS x (mem_sdiff.mpr ⟨tl (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
    have dU (x) (hx : x ∈ U) := regS x (mem_sdiff.mpr ⟨ul hx,uS hx⟩)
    let p := ∑ x ∈ U, (mask G P x).card
    let q := ∑ x ∈ U, (mask G Q x).card
    let f := ∑ x ∈ U, (mask G F x).card
    let z := ∑ x ∈ U, (mask G U x).card
    have p5 : P.card = 5 := by omega
    have q5 : Q.card = 5 := by omega
    have sp := sum_congr (s₁ := P) rfl rp
    have sq := sum_congr (s₁ := Q) rfl rq
    have sf := sum_congr (s₁ := F) rfl rf
    have su := sum_congr (s₁ := U) rfl ru
    rw [sum_congr rfl dP] at sp
    rw [sum_congr rfl dQ] at sq
    rw [sum_congr rfl dU] at su
    simp only [sum_add_distrib,sum_const,p5,q5,two,four,Nat.nsmul_eq_mul] at sp sq sf su
    rw [internal_sum G P U] at sp
    rw [internal_sum G Q P,internal_sum G Q U] at sq
    rw [internal_sum G F U] at sf
    have split := sum_union (f := fun x => G.degree x) dp
    rw [Fp,wS,sum_congr rfl dP,sum_const,p5,Nat.nsmul_eq_mul] at split
    change _ = _ + p at sp
    change _ = _ + q at sq
    change _ = 4*6 + f at sf
    change 2*8 = f+p+q+z at su
    obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp two
    have hu : u ∈ U := uv ▸ mem_insert_self _ _
    have hv : v ∈ U := uv ▸ mem_insert_of_mem (mem_singleton_self _)
    have puv : p = (mask G P u).card + (mask G P v).card := by simp only [p,uv,sum_pair ne]
    have quv : q = (mask G Q u).card + (mask G Q v).card := by simp only [q,uv,sum_pair ne]
    have uu (i) (hi : i ∈ U) : (mask G U i).card ≤ 1 := by
      have sub : mask G U i ⊆ U.erase i := fun j hj => mem_erase.mpr
        ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1).ne.symm,(mem_inter.mp hj).2⟩
      have h := card_le_card sub; rw [card_erase_of_mem hi,two] at h; exact h
    have zz := sum_le_sum (s := U) uu
    change z ≤ _ at zz; rw [sum_const,two,Nat.nsmul_eq_mul] at zz
    have bounds (i) (hi : i ∈ U) : (mask G P i).card ≤ 4 ∧ (mask G Q i).card ≤ 4 := by
      have h := ru i hi; rw [dU i hi] at h
      have s := nearS i hi (uS hi); have t := nearT i hi (uT hi)
      rw [ms] at s; rw [mt] at t; omega
    have cross (I J : Finset V) (j5 : J.card = 5)
        (row : ∀ i ∈ I, 8 = 3 + (mask G J i).card + (mask G U i).card)
        (i : V) : (mask G I i).card = 0 ∨ (mask G J i).card ≤ 2 := by
      by_cases h : (mask G I i).card = 0
      · exact Or.inl h
      obtain ⟨v,vi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp vi).1
      have r := row v (mem_inter.mp vi).2
      have ub := card_le_card (show mask G U v ⊆ U from inter_subset_right)
      have jb := card_le_card (show mask G J i ∪ mask G J v ⊆ J from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G sat.prop J edge),j5] at jb
      exact Or.inr (by omega)
    have pRow (i) (hi : i ∈ P) := (dP i hi).symm.trans (rp i hi)
    have qRow (i) (hi : i ∈ Q) := (dQ i hi).symm.trans (rq i hi)
    have bu := bounds u hu; have bv := bounds v hv
    have ku := cross P Q q5 pRow u; have kv := cross P Q q5 pRow v
    have ju := cross Q P p5 qRow u; have jv := cross Q P p5 qRow v
    omega
  · have five : F.card = 5 := by omega
    have three : U.card = 3 := by omega
    have counts := high_side_balance G A U ia ul noHigh (fun x hx => (da x).mp hx)
      (fun x ux => low x (ul ux)) bad
    change A.card*9 + U.card*8 + 18 ≤ G.edgeFinset.card + (∑ x ∈ U, (mask G U x).card) + ∑ x ∈ U, δ x at counts
    let W := Aᶜ \ U
    have parts := sum_sdiff ul (f := δ)
    change (∑ x ∈ W, δ x) + _ = _ at parts
    have im := three_internal G sat.prop U three
    have small : (∑ x ∈ W, δ x) ≤ 1 := by omega
    have ws : S ⊆ W := fun x hx => mem_sdiff.mpr ⟨sl hx,fun h => uS h hx⟩
    have wt : T ⊆ W := fun x hx => mem_sdiff.mpr ⟨tl hx,fun h => uT h hx⟩
    obtain ⟨v,hv,dv⟩ := (frontier_89 G sat.prop order cap mass bad).2.2.2 a ha
    have deficit := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (ws hv)
    have one : 1 ≤ δ v := by dsimp [δ]; omega
    have middle : ∃ m ∈ U, 2 ≤ (mask G U m).card := by
      by_contra! no
      have h := sum_le_sum (s := U) (g := fun _ => 1) (fun i hi => Nat.le_of_lt_succ (no i hi))
      rw [sum_const,three,Nat.nsmul_eq_mul] at h; omega
    obtain ⟨m,hm,dm⟩ := middle
    have push (I : Finset V) (iw : I ⊆ W) (ir : Independent G I) (sz : I.card = 9) (out : m ∉ I) :
        G.degree m ≤ 2 * (mask G I m).card := by
      have h := sw I {m} (disjoint_singleton_right.mpr out) ir
        (fun x hx y hy => by simpa only [mem_singleton.mp hx,mem_singleton.mp hy] using G.loopless.irrefl m)
      simp only [sum_singleton] at h
      have d := charge I W iw
      have score := ledger I (iw.trans sdiff_subset); rw [sz] at score; omega
    have s := push S ws indS ns (uS hm); have t := push T wt indT nt (uT hm)
    rw [ms] at s; rw [mt] at t
    have inc (f) (hf : f ∈ mask G F m) : 1 ≤ δ f := by
      have mf := (G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1
      have r := rf f (mem_inter.mp hf).2
      have ub := card_le_card (show mask G U m ∪ mask G U f ⊆ U from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G sat.prop U mf),three] at ub
      dsimp [δ]; omega
    have n := sum_le_sum inc
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at n
    have z := charge (mask G F m) W (inter_subset_right.trans (show F ⊆ W from inter_subset_left.trans ws))
    have d := ru m hm; omega

/-- The only possible number of degree-nine vertices left at 89 edges is seven.
The graph need not be maximal triangle-free. -/
theorem degree_nine_89_except_seven (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (count : (univ.filter (fun x => G.degree x = 9)).card ≠ 7) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases six : (univ.filter (fun x => G.degree x = 9)).card = 6
  · by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
    · exact six_nines_89 G sat order cap mass six
    exact nonsaturated_step_from_87 G ht order cap (by omega) sat
      (fun H tri hc added => degree_nine_from_90 H tri order hc (by omega))
  exact degree_nine_89_except_six_seven G ht order cap mass six count

/-- In the remaining seven-high case, all but at most one low vertex must
have a degree-nine neighbor. Adding two uncovered vertices to the high side
gives enough crossing edges even if the two are adjacent. -/
theorem seven_high_cover_89 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    (Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A).card ≤ 1 := by
  classical
  intro A
  change A.card = 7 at seven
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  let K := Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A
  change K.card ≤ 1
  by_contra! many
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp many
  let U : Finset V := {x,y}
  have u2 : U.card = 2 := card_pair ne
  have uk : U ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
  have ul : U ⊆ Aᶜ := uk.trans (filter_subset _ _)
  have lo (u) (hu : u ∈ U) : G.degree u ≤ 8 := by
    have h := mt (da u).mpr (mem_compl.mp (ul hu)); have := cap u; omega
  have outside {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ :=
    fun _ e => mem_compl.mpr (disjoint_left.mp (mem_filter.mp (uk hu)).2 e)
  have bound := high_side_balance G A U ia ul outside (fun v hv => (da v).mp hv) lo bad
  have budget := (frontier_89 G ht order cap mass bad).2.2.1
  change (∑ x ∈ Aᶜ, (8-G.degree x)) + 2 = A.card at budget
  have d := sum_le_sum_of_subset_of_nonneg (f := fun x => 8-G.degree x) ul (fun _ _ _ => Nat.zero_le _)
  have row (u) (hu : u ∈ U) : (mask G U u).card ≤ 1 := by
    have sub : mask G U u ⊆ U.erase u := fun z hz => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).ne.symm,(mem_inter.mp hz).2⟩
    have c := card_le_card sub; rw [card_erase_of_mem hu,u2] at c; exact c
  have ins := sum_le_sum (s := U) row
  rw [sum_const,u2,Nat.nsmul_eq_mul] at ins
  omega

/-- A seven-high obstruction at mass 89 needs at least three distinct open
neighborhoods among its degree-nine vertices. -/
theorem seven_three_neighborhoods_89 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    3 ≤ ((univ.filter (fun x => G.degree x = 9)).image (fun x => G.neighborFinset x)).card := by
  classical
  let A := univ.filter (fun x => G.degree x = 9)
  let N := A.image (fun x => G.neighborFinset x)
  let K := Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A
  let δ (x : V) := 8 - G.degree x
  have cov : K.card ≤ 1 := seven_high_cover_89 G ht order cap mass seven bad
  change A.card = 7 at seven
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have low {x} (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have h := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  have budget := (frontier_89 G ht order cap mass bad).2.2.1
  change (∑ x ∈ Aᶜ, δ x) + 2 = A.card at budget
  let cls (I : Finset V) := A.filter fun x => G.neighborFinset x = I
  have properties {I} (h : I ∈ N) : I.card = 9 ∧ I ⊆ Aᶜ ∧ Independent G I := by
    obtain ⟨i,ai,rfl⟩ := mem_image.mp h
    exact ⟨(G.card_neighborFinset_eq_degree _).trans ((da i).mp ai),
      fun x hx => mem_compl.mpr fun ax => ia i ai x ax ((G.mem_neighborFinset _ _).mp hx),
      fun x hx y hy => neighbor_independent G ht i x y hx hy⟩
  have uncovered {I : Finset V} (incl : ∀ v ∈ A, G.neighborFinset v ⊆ I) : Aᶜ \ I ⊆ K := by
    intro u hu; refine mem_filter.mpr ⟨(mem_sdiff.mp hu).1,disjoint_left.mpr ?_⟩
    intro v vu va; exact (mem_sdiff.mp hu).2 (incl v va ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vu).symm))
  change 3 ≤ N.card
  by_contra! small
  have two : N.card = 2 := by
    by_contra ne
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    let S := G.neighborFinset a
    have ns : S ∈ N := mem_image_of_mem _ ha
    have incl (z) (az : z ∈ A) : G.neighborFinset z ⊆ S :=
      (card_le_one.mp (show N.card ≤ 1 by omega) _ (mem_image_of_mem _ az) _ ns).subset
    have c := card_le_card (uncovered incl)
    obtain ⟨size,sub,_⟩ := properties ns
    rw [card_sdiff_of_subset sub,card_compl,order,seven,size] at c; omega
  obtain ⟨S,T,dif,st⟩ := card_eq_two.mp two
  obtain ⟨S,T,dif,st,sorted⟩ : ∃ S T : Finset V, S ≠ T ∧ N = {S,T} ∧ (cls S).card ≤ (cls T).card := by
    by_cases le : (cls S).card ≤ (cls T).card
    · exact ⟨S,T,dif,st,le⟩
    · exact ⟨T,S,dif.symm,st.trans (pair_comm S T),by omega⟩
  let X := cls S
  let Y := cls T
  let F := S ∩ T
  let P := S \ T
  let Q := T \ S
  let U := Aᶜ \ (S ∪ T)
  change X.card ≤ Y.card at sorted
  obtain ⟨nS,sl,indS⟩ := properties (show S ∈ N by rw [st]; simp)
  obtain ⟨nT,tl,indT⟩ := properties (show T ∈ N by rw [st]; simp)
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ A := filter_subset _ _
  have sx (x) (hx : x ∈ X) : G.neighborFinset x = S := (mem_filter.mp hx).2
  have ty (x) (hx : x ∈ Y) : G.neighborFinset x = T := (mem_filter.mp hx).2
  have whole : X ∪ Y = A := by
    apply Subset.antisymm (union_subset xs ys)
    intro x ax
    have h : G.neighborFinset x ∈ N := mem_image_of_mem _ ax
    rw [st,mem_insert,mem_singleton] at h
    exact h.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨ax,e⟩)) (fun e => mem_union_right _ (mem_filter.mpr ⟨ax,e⟩))
  have num := card_union_of_disjoint (show Disjoint X Y from disjoint_left.mpr fun x hx hy => dif ((sx x hx).symm.trans (ty x hy)))
  rw [whole,seven] at num
  have usub : U ⊆ K := uncovered fun x ax => by
    rw [← whole] at ax; rcases mem_union.mp ax with hx|hy
    · rw [sx x hx]; exact subset_union_left
    · rw [ty x hy]; exact subset_union_right
  have ucap := card_le_card usub
  have uc := card_sdiff_of_subset (union_subset sl tl)
  change U.card = _ at uc; rw [card_compl,order,seven] at uc
  have un := card_union_add_card_inter S T
  change _ + F.card = _ at un
  have fcap : F.card ≤ 4 := by omega
  have ledger (R : Finset V) (rl : R ⊆ Aᶜ) : (∑ z ∈ R, G.degree z) + (∑ z ∈ R, δ z) = R.card*8 := by
    rw [← sum_add_distrib]
    have row (x) (hx : x ∈ R) : G.degree x + δ x = 8 := by have := low (rl hx); dsimp [δ]; omega
    rw [sum_congr rfl row,sum_const,Nat.nsmul_eq_mul]
  have switch (I Z : Finset V) (il : I ⊆ Aᶜ) (ii : Independent G I) (za : Z ⊆ A)
      (over : ∀ z ∈ Z, (mask G I z).card = F.card) :
      (∑ x ∈ I, G.degree x) + Z.card*9 ≤ 71 + 2 * (Z.card*F.card) := by
    have sep : Disjoint I Z := disjoint_left.mpr fun _ i z => (mem_compl.mp (il i)) (za z)
    have h := transfer G I Z sep ii (fun x hx y hy => ia x (za hx) y (za hy))
    have f : 34 < lossOn G univ (fun x => decide (x ∈ I ∪ Z)) := by by_contra! yes; exact bad ⟨_,yes⟩
    rw [sum_congr rfl over,sum_congr rfl (fun z (hz : z ∈ Z) => (da z).mp (za hz))] at h
    simp only [sum_const,Nat.nsmul_eq_mul] at h; omega
  have swS := switch S Y sl indS ys (fun z hz => by rw [mask,ty z hz,inter_comm])
  have swT := switch T X tl indT xs (fun z hz => by rw [mask,sx z hz])
  have dS := ledger S sl
  have ds := sum_sdiff sl (f := δ)
  have four : F.card = 4 := by
    by_contra no
    have h := Nat.mul_le_mul_left Y.card (show F.card ≤ 3 by omega)
    omega
  rw [four] at swS swT
  have y4 : Y.card = 4 := by omega
  have x3 : X.card = 3 := by omega
  have one : U.card = 1 := by omega
  have reg (v) (vl : v ∈ Aᶜ) (out : v ∉ S) : G.degree v = 8 := by
    have d := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨vl,out⟩)
    change 8-G.degree v ≤ _ at d; have := low vl; omega
  obtain ⟨_,rq,rf,ru⟩ := class_rows G whole dif sl tl indS indT xs ys sx ty
  change ∀ x ∈ Q, G.degree x = Y.card + (mask G P x).card + (mask G U x).card at rq
  change ∀ x ∈ F, G.degree x = A.card + (mask G U x).card at rf
  change ∀ x ∈ U, G.degree x = (mask G F x).card + (mask G P x).card + (mask G Q x).card + (mask G U x).card at ru
  have q8 (q) (hq : q ∈ Q) : G.degree q = 8 := reg q (tl (mem_sdiff.mp hq).1) (mem_sdiff.mp hq).2
  have pcard := card_sdiff_add_card_inter S T
  change P.card + F.card = _ at pcard
  have qcard := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at qcard; change Q.card + F.card = _ at qcard
  have split : F ∪ Q = T := by ext x; simp [F,Q]; tauto
  have dt : Disjoint F Q := disjoint_left.mpr fun _ f q => (mem_sdiff.mp q).2 (mem_inter.mp f).1
  have ts := sum_union (f := fun x => G.degree x) dt
  rw [split,sum_congr rfl q8,sum_const,Nat.nsmul_eq_mul] at ts
  have fs := sum_congr (s₁ := F) rfl rf
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,seven,four] at fs
  have zero : (∑ z ∈ F, (mask G U z).card) = 0 := by omega
  obtain ⟨u,single⟩ := card_eq_one.mp one
  rw [internal_sum G F U,single,sum_singleton] at zero
  have hu : u ∈ U := single ▸ mem_singleton_self _
  have d8 := reg u (mem_sdiff.mp hu).1 (fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h))
  have row := ru u hu
  have noLoop : mask G U u = ∅ := by ext z; simp [mask,single]
  rw [noLoop,card_empty,zero,d8] at row
  have bp := card_le_card (show mask G P u ⊆ P from inter_subset_right)
  have bq := card_le_card (show mask G Q u ⊆ Q from inter_subset_right)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (mask G Q u).card by omega)
  have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hq).1
  have qr := rq q (mem_inter.mp hq).2
  rw [q8 q (mem_inter.mp hq).2,y4] at qr
  have bound := card_le_card (show mask G P q ∪ mask G P u ⊆ P from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G ht P edge.symm)] at bound
  have qu := card_le_card (show mask G U q ⊆ U from inter_subset_right)
  omega
private noncomputable def familyScore {I : Type*} [Fintype I] [DecidableEq I] (S : I → Finset V) (J : Finset I) : ℕ :=
  (J.biUnion S).card + (univ.filter fun x => ∀ j ∈ J, x ∈ S j).card

private theorem family_step {I : Type*} [Fintype I] [DecidableEq I] (S : I → Finset V) (J : Finset I) (j : I)
    (α : ℕ) (size : (S j).card = α) (ij : Independent G (S j)) (ind : ∀ i ∈ J, Independent G (S i))
    (bound : ∀ T, Independent G T → T.card ≤ α) (hj : J.Nonempty) :
    familyScore S J ≤ familyScore S (insert j J) := by
  classical
  unfold familyScore
  let B := J.biUnion S
  let F := univ.filter fun x => ∀ i ∈ J, x ∈ S i
  let T := S j
  have order : T.card = α := size
  have mix : ∀ v ∈ F, ∀ w ∈ B, ¬ G.Adj v w := by
    intro v hv w hw
    obtain ⟨i,hi,wi⟩ := mem_biUnion.mp hw
    exact ind i hi v ((mem_filter.mp hv).2 i hi) w wi
  have fb : F ⊆ B := by
    obtain ⟨i,hi⟩ := hj
    exact fun _ hf => mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hf).2 i hi⟩
  have trial : Independent G ((F \ T) ∪ (T ∩ B)) := by
    intro x hx y hy
    rcases mem_union.mp hx with fx|tx <;> rcases mem_union.mp hy with fy|ty
    · exact mix _ (mem_sdiff.mp fx).1 _ (fb (mem_sdiff.mp fy).1)
    · exact mix _ (mem_sdiff.mp fx).1 _ (mem_inter.mp ty).2
    · exact fun e => mix _ (mem_sdiff.mp fy).1 _ (mem_inter.mp tx).2 e.symm
    · exact ij _ (mem_inter.mp tx).1 _ (mem_inter.mp ty).1
  have count := bound _ trial
  have sep : Disjoint (F \ T) (T ∩ B) := disjoint_left.mpr fun _ f t => (mem_sdiff.mp f).2 (mem_inter.mp t).1
  rw [card_union_of_disjoint sep] at count
  have loss := card_sdiff_add_card_inter F T
  have gain := card_union_add_card_inter T B
  have eq : (univ.filter fun x => ∀ i ∈ insert j J, x ∈ S i) = F ∩ T := by
    ext x; simp [F,T,and_comm]
  rw [biUnion_insert,eq]; change B.card + F.card ≤ (T ∪ B).card + (F ∩ T).card; omega

/-- Hajnal's inequality for the union and intersection of maximum independent sets. -/
private theorem maximum_family {I : Type*} [Fintype I] [DecidableEq I] (S : I → Finset V) (J : Finset I)
    (α : ℕ) (size : ∀ j ∈ J, (S j).card = α) (ind : ∀ j ∈ J, Independent G (S j))
    (bound : ∀ T, Independent G T → T.card ≤ α) (non : J.Nonempty) :
    2*α ≤ familyScore S J := by
  classical
  induction J using Finset.induction_on with
  | empty => simp at non
  | @insert j J fresh ih =>
    by_cases hj : J.Nonempty
    · exact (ih (fun i hi => size i (mem_insert_of_mem hi)) (fun i hi => ind i (mem_insert_of_mem hi)) hj).trans
        (family_step G S J j α (size j (mem_insert_self _ _)) (ind j (mem_insert_self _ _))
          (fun i hi => ind i (mem_insert_of_mem hi)) bound hj)
    · rw [not_nonempty_iff_eq_empty] at hj
      subst J
      have h := size j (mem_insert_self _ _)
      simp [familyScore,h,two_mul]

private theorem seven_common_core (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : 88 ≤ G.edgeFinset.card)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    (α : ∀ T, Independent G T → T.card ≤ 9)
    (cover : let A := univ.filter (fun x => G.degree x = 9)
             let K := Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A
             K.card ≤ 1 ∧ ∀ x ∈ K, G.degree x ≤ G.edgeFinset.card-81) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card ≤ 1 ∧ 3 + K.card ≤ F.card ∧ F.card ≤ 4 ∧
      (∀ f ∈ F, G.neighborFinset f = A ∪ K) ∧
      (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 2*G.edgeFinset.card-126 ∧
      (∀ x ∈ M, (mask G M x).card + F.card ≤ 9) ∧
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9) := by
  classical
  intro A F K M
  let δ (x : V) := 8-G.degree x
  let B := A.biUnion fun a => G.neighborFinset a
  change A.card = 7 at seven
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have lo {x} (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have h := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
  have apos : A.Nonempty := card_pos.mp (by omega)
  have haj := maximum_family G (fun a => G.neighborFinset a) A 9
    (fun a ha => (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha))
    (fun a _ => fun x hx y hy => neighbor_independent G sat.prop a x y hx hy) α apos
  change 2*9 ≤ B.card + F.card at haj
  have bl : B ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  have fb : F ⊆ B := by
    obtain ⟨a,ha⟩ := apos
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have ucard := card_sdiff_of_subset bl
  change K.card = Aᶜ.card - B.card at ucard
  have lowcard : Aᶜ.card = 15 := by rw [card_compl,order,seven]
  have kset : K = Aᶜ.filter (fun u => Disjoint (G.neighborFinset u) A) := by
    ext u
    have eq : u ∈ B ↔ ∃ a ∈ A, a ∈ G.neighborFinset u := by
      simp [B,G.adj_comm u]
    simp only [K,mem_sdiff,mem_filter,Finset.disjoint_left]
    change (_ ∧ u ∉ B) ↔ _
    rw [eq]; apply and_congr_right; intro _
    exact ⟨fun h a n ha => h ⟨a,ha,n⟩,fun h ⟨a,ha,n⟩ => h n ha⟩
  obtain ⟨k1,degreeK⟩ := cover
  change (Aᶜ.filter (fun u => Disjoint (G.neighborFinset u) A)).card ≤ 1 at k1
  change ∀ x ∈ Aᶜ.filter (fun u => Disjoint (G.neighborFinset u) A), G.degree x ≤ G.edgeFinset.card-81 at degreeK
  rw [← kset] at k1 degreeK
  have cb := card_le_card bl
  have big : 3+K.card ≤ F.card := by omega
  have fl : F ⊆ Aᶜ := fb.trans bl
  have kl : K ⊆ Aᶜ := sdiff_subset
  have dFK : Disjoint F K := disjoint_left.mpr fun x fx kx => (mem_sdiff.mp kx).2 (fb fx)
  have ki : Independent G K := by
    intro x hx y hy; have h := card_le_one.mp k1 x hx y hy; rw [h]; exact G.loopless.irrefl y
  have ik : Independent G (A ∪ K) := by
    intro x hx y hy; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay
    · exact fun e => (mem_sdiff.mp ky).2 (mem_biUnion.mpr ⟨x,ax,(G.mem_neighborFinset _ _).mpr e⟩)
    · exact fun e => (mem_sdiff.mp kx).2 (mem_biUnion.mpr ⟨y,ay,(G.mem_neighborFinset _ _).mpr e.symm⟩)
    · exact ki x kx y ky
  have twins (f) (hf : f ∈ F) : G.neighborFinset f = A ∪ K := by
    apply complete_to_independent G sat ik (fun h => (mem_union.mp h).elim (mem_compl.mp (fl hf)) (disjoint_left.mp dFK hf))
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
      intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
      exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have ml : M ⊆ Aᶜ := sdiff_subset
  have mf {x} (hx : x ∈ M) : x ∉ F := fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
  have mk {x} (hx : x ∈ M) : x ∉ K := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
  have avoid {f v} (hf : f ∈ F) (hv : v ∈ M) : ¬ G.Adj f v := by
    intro e; have n := (G.mem_neighborFinset _ _).mpr e; rw [twins f hf] at n
    exact (mem_union.mp n).elim (mem_compl.mp (ml hv)) (mk hv)
  have fi : Independent G F := by
    obtain ⟨a,ha⟩ := apos
    exact fun x hx y hy => neighbor_independent G sat.prop a x y ((mem_filter.mp hx).2 a ha) ((mem_filter.mp hy).2 a ha)
  have localBound (v) (_ : v ∈ M) : (mask G M v).card + F.card ≤ 9 := by
    have ind : Independent G (mask G M v ∪ F) := by
      intro x hx y hy; rcases mem_union.mp hx with nx|fx <;> rcases mem_union.mp hy with ny|fy
      · exact neighbor_independent G sat.prop v x y (mem_inter.mp nx).1 (mem_inter.mp ny).1
      · exact fun e => avoid fy (mem_inter.mp nx).2 e.symm
      · exact avoid fx (mem_inter.mp ny).2
      · exact fi x fx y fy
    have dis : Disjoint (mask G M v) F := disjoint_left.mpr fun _ m => mf (mem_inter.mp m).2
    simpa only [card_union_of_disjoint dis] using α _ ind
  let C := A ∪ K
  have ac : Disjoint A K := disjoint_left.mpr fun x ax kx => (mem_compl.mp (kl kx)) ax
  have ct : (∑ x ∈ C, G.degree x) = 63 + ∑ x ∈ K, G.degree x := by
    rw [show C = A ∪ K from rfl,sum_union ac,sum_congr rfl (fun x (hx : x ∈ A) => (da x).mp hx),sum_const,seven,Nat.nsmul_eq_mul]
  have rem : Cᶜ = F ∪ M := by
    ext x
    by_cases fx : x ∈ F
    · have ax := mem_compl.mp (fl fx); have kx := disjoint_left.mp dFK fx; simp [C,fx,ax,kx]
    · simp [C,M,fx]
  have cm : Disjoint F M := disjoint_left.mpr fun _ f m => mf m f
  have noC (x) (hx : x ∈ C) : mask G Cᶜ x = G.neighborFinset x := by
    apply inter_eq_left.mpr; intro y hy
    exact mem_compl.mpr fun cy => ik x hx y cy ((G.mem_neighborFinset _ _).mp hy)
  have split (x) : (mask G C x).card + (mask G Cᶜ x).card = G.degree x := by
    rw [← mask_add G x _ _ disjoint_compl_right,union_compl]; simp [mask]
  have cross := internal_sum G C Cᶜ
  rw [sum_congr rfl (fun x hx => congrArg Finset.card (noC x hx) |>.trans (G.card_neighborFinset_eq_degree x)),ct] at cross
  have ds := sum_add_sum_compl C (fun x => G.degree x)
  rw [ct,G.sum_degrees_eq_twice_card_edges] at ds
  have cs := sum_congr (s₁ := Cᶜ) rfl (fun x (_ : x ∈ Cᶜ) => split x)
  rw [sum_add_distrib,← cross] at cs
  have fm (x) (hx : x ∈ M) : mask G Cᶜ x = mask G M x := by
    ext y; simp only [mask,mem_inter,rem,mem_union]
    exact ⟨fun ⟨ny,or⟩ => ⟨ny,or.resolve_left (fun fy => avoid fy hx ((G.mem_neighborFinset _ _).mp ny).symm)⟩,
      fun ⟨ny,my⟩ => ⟨ny,Or.inr my⟩⟩
  have ff (x) (hx : x ∈ F) : (mask G Cᶜ x).card = 0 := by simp [mask,twins x hx,← show C = A ∪ K from rfl]
  have parts := sum_union (f := fun x => (mask G Cᶜ x).card) cm
  rw [← rem,sum_congr rfl ff,sum_const_zero,zero_add,sum_congr rfl (fun x hx => congrArg Finset.card (fm x hx))] at parts
  have balance : (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 2*G.edgeFinset.card-126 := by omega
  have kc := sum_le_sum degreeK
  rw [sum_const,Nat.nsmul_eq_mul] at kc
  have kd := Nat.mul_le_mul_right (G.edgeFinset.card-81) k1
  rw [one_mul] at kd
  have mc := card_sdiff_of_subset (union_subset fl kl)
  change M.card = Aᶜ.card - (F ∪ K).card at mc
  rw [lowcard,card_union_of_disjoint dFK] at mc
  have fcap : F.card ≤ 4 := by
    by_contra! large
    have row (x) (hx : x ∈ M) : (mask G M x).card ≤ 4 := by have := localBound x hx; omega
    have sum := sum_le_sum row
    rw [sum_const,Nat.nsmul_eq_mul] at sum
    have positive : K.card ≠ 0 := by
      intro zero
      rw [zero,zero_mul] at kc
      omega
    have nine : M.card = 9 := by omega
    apply no_four_regular_nine G sat.prop M nine
    intro v hv; have i := sum_erase_add M (fun x => (mask G M x).card) hv
    have j := sum_le_sum (s := M.erase v) (fun x hx => row x (mem_erase.mp hx).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hv,nine] at j
    have := row v hv; omega
  exact ⟨k1,big,fcap,twins,balance,localBound,α⟩

/-- The common high neighbors are twins, with the residual edge count determined by the uncovered vertices. -/
theorem seven_common_core_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card ≤ 1 ∧ 3 + K.card ≤ F.card ∧ F.card ≤ 4 ∧
      (∀ f ∈ F, G.neighborFinset f = A ∪ K) ∧
      (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 52 ∧
      (∀ x ∈ M, (mask G M x).card + F.card ≤ 9) ∧
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9) := by
  classical
  have alpha : ∀ I, Independent G I → I.card ≤ 9 := by
    let A := univ.filter (fun x => G.degree x = 9)
    let δ (x : V) := 8-G.degree x
    change A.card = 7 at seven
    have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
    have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
    have lo {x} (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
      have h := mt (da x).mpr (mem_compl.mp hx); have := cap x; omega
    have budget := (frontier_89 G sat.prop order cap mass bad).2.2.1
    change (∑ x ∈ Aᶜ, δ x) + 2 = A.card at budget
    have allD := sum_add_sum_compl A δ
    have zero : (∑ a ∈ A, δ a) = 0 := sum_eq_zero fun a ha => by simp [δ,(da a).mp ha]
    rw [zero,zero_add] at allD
    have α (T : Finset V) (it : Independent G T) : T.card ≤ 9 := by
      have eq := independent_identity G T it
      have fail : 34 < lossOn G univ (fun v => decide (v ∈ T)) := by by_contra! yes; exact bad ⟨_,yes⟩
      have row (v) (_ : v ∈ T) : 8 ≤ G.degree v + δ v := by dsimp [δ]; omega
      have sum := sum_le_sum row
      simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at sum
      have avail := sum_le_univ_sum_of_nonneg (s := T) (f := δ) (fun _ => Nat.zero_le _)
      omega
    exact α
  let A := univ.filter (fun x => G.degree x = 9)
  let K := Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A
  have cov : K.card ≤ 1 ∧ ∀ x ∈ K, G.degree x ≤ G.edgeFinset.card-81 := by
    refine ⟨seven_high_cover_89 G sat.prop order cap mass seven bad,?_⟩
    intro x hx
    have ne : G.degree x ≠ 9 := fun h => (mem_compl.mp (mem_filter.mp hx).1) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap x
    omega
  simpa only [mass] using seven_common_core G sat order cap (by omega) seven bad alpha cov

/-- At least 26 edges force at most five residual neighborhood types in
an eleven-vertex triangle-free graph of independence number at most five. -/
private theorem eleven_dense_masks_ge (ht : G.CliqueFree 3) (M : Finset V) (size : M.card = 11)
    (edges : (∑ v ∈ M, (mask G M v).card) ≥ 52)
    (α : ∀ I ⊆ M, Independent G I → I.card ≤ 5) :
    (M.image (fun v => mask G M v)).card ≤ 5 := by
  classical
  let d (x : V) := (mask G M x).card
  have ind (x) : Independent G (mask G M x) := fun i hi j hj => neighbor_independent G ht x i j
    (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have cap (x) : d x ≤ 5 := α _ inter_subset_right (ind x)
  let H := M.filter fun x => d x = 5
  have charge (x) (_ : x ∈ M) : d x ≤ 4 + (if d x = 5 then 1 else 0) := by
    have := cap x; split <;> omega
  have total := sum_le_sum charge
  simp only [sum_add_distrib,sum_const,size,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at total
  change (∑ x ∈ M, (mask G M x).card) ≤ 11*4 + H.card at total
  have adj : ¬ Independent G H := fun h => by have := α H (filter_subset _ _) h; omega
  unfold Independent at adj; push Not at adj
  obtain ⟨u,uh,v,vh,uv⟩ := adj
  let P := mask G M u
  let Q := mask G M v
  have p5 : P.card = 5 := (mem_filter.mp uh).2
  have q5 : Q.card = 5 := (mem_filter.mp vh).2
  have pq : Disjoint P Q := mask_disjoint G ht M uv
  have sub : P ∪ Q ⊆ M := union_subset inter_subset_right inter_subset_right
  obtain ⟨z,sz⟩ := card_eq_one.mp (show (M \ (P ∪ Q)).card = 1 by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint pq,size,p5,q5])
  have zh : z ∈ M \ (P ∪ Q) := sz ▸ mem_singleton_self _
  obtain ⟨zm,zout⟩ := mem_sdiff.mp zh
  have zp : z ∉ P := fun h => zout (mem_union_left _ h)
  have zq : z ∉ Q := fun h => zout (mem_union_right _ h)
  have parts : P ∪ Q ∪ {z} = M := sz ▸ union_sdiff_of_subset sub
  have ip : Independent G P := ind u
  have iq : Independent G Q := ind v
  let X := mask G P z
  let Y := mask G Q z
  have non (I : Finset V) (hi : I ⊆ M) (ii : Independent G I) (card : I.card = 5) (out : z ∉ I) :
      0 < (mask G I z).card := by
    by_contra! no
    have noEdge {x} (hx : x ∈ I) (e : G.Adj z x) : False := by
      have c := card_pos.mpr (show (mask G I z).Nonempty from ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hx⟩⟩); omega
    have independent : Independent G (insert z I) := by
      intro x hx y hy; rcases mem_insert.mp hx with h|hx <;> rcases mem_insert.mp hy with k|hy
      · subst x; subst y; exact G.loopless.irrefl _
      · subst x; exact noEdge hy
      · subst y; exact fun e => noEdge hx e.symm
      · exact ii x hx y hy
    have bound := α _ (insert_subset zm hi) independent; rw [card_insert_of_notMem out,card] at bound; omega
  have xp : 0 < X.card := non P inter_subset_right ip p5 zp
  have yp : 0 < Y.card := non Q inter_subset_right iq q5 zq
  have dz : Disjoint (P ∪ Q) {z} := disjoint_singleton_right.mpr zout
  let flag (x : V) : ℕ := if G.Adj z x then 1 else 0
  have ledger (x) : d x = (mask G P x).card + (mask G Q x).card + flag x := by
    change (mask G M x).card = _
    rw [← parts,mask_add G x _ _ dz,mask_add G x _ _ pq]
    by_cases e : G.Adj z x <;> simp [mask,flag,G.adj_comm x z,e]
  have emptyMask {I : Finset V} (ii : Independent G I) {x} (hx : x ∈ I) : mask G I x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => ii x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have rp (x) (hx : x ∈ P) : d x = (mask G Q x).card + flag x := by simpa [emptyMask ip hx] using ledger x
  have rq (x) (hx : x ∈ Q) : d x = (mask G P x).card + flag x := by simpa [emptyMask iq hx] using ledger x
  have rz : d z = X.card + Y.card := by simpa [flag,X,Y] using ledger z
  have flagSum (I : Finset V) : (∑ x ∈ I, flag x) = (mask G I z).card := by
    have eq : I.filter (G.Adj z) = mask G I z := by ext; simp [mask,and_comm]
    simp [flag,eq]
  have sum := sum_union (f := d) dz
  rw [parts,sum_union pq,sum_singleton,rz,sum_congr rfl rp,sum_congr rfl rq,sum_add_distrib,sum_add_distrib,
    flagSum,flagSum,internal_sum G Q P] at sum
  change (∑ x ∈ M, (mask G M x).card) = (_ + X.card) + (_ + Y.card) + (X.card + Y.card) at sum
  have m : (∑ x ∈ P, (mask G Q x).card) + X.card + Y.card ≥ 26 := by omega
  have flip : (∑ x ∈ Q, (mask G P x).card) + Y.card + X.card ≥ 26 := by rw [internal_sum G Q P]; omega
  have rows (I J : Finset V) (i5 : I.card = 5) (j5 : J.card = 5)
      (ii : Independent G I) (split : I ∪ J ∪ {z} = M) (posI : 0 < (mask G I z).card) (posJ : 0 < (mask G J z).card)
      (count : (∑ x ∈ I, (mask G J x).card) + (mask G I z).card + (mask G J z).card ≥ 26) :
      ∀ x ∈ I, mask G M x = J ∨ mask G M x = insert z (J \ mask G J z) := by
    let p := (mask G I z).card
    let q := (mask G J z).card
    let miss (x : V) := 5-(mask G J x).card
    let need (x : V) := if G.Adj z x then q else 0
    have eq (x) (_ : x ∈ I) : (mask G J x).card + miss x = 5 := by
      have := (card_le_card (show mask G J x ⊆ J from inter_subset_right)).trans_eq j5; dsimp [miss]; omega
    have lower (x) (hx : x ∈ I) : need x ≤ miss x := by
      by_cases e : G.Adj z x
      · have h := card_le_card (show mask G J z ∪ mask G J x ⊆ J from union_subset inter_subset_right inter_subset_right)
        rw [card_union_of_disjoint (mask_disjoint G ht J e),j5] at h
        have := eq x hx; simpa [need,e,q] using (show (mask G J z).card ≤ miss x by omega)
      · simp [need,e]
    have s1 := sum_congr rfl eq; rw [sum_add_distrib,sum_const,i5,Nat.nsmul_eq_mul] at s1
    have fi : I.filter (G.Adj z) = mask G I z := by ext; simp [mask,and_comm]
    have s2 : (∑ x ∈ I, need x) = p*q := by simp [need,p,sum_ite,fi]
    have mul : p+q ≤ p*q+1 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero posI.ne'
      obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero posJ.ne'
      change (mask G I z).card + (mask G J z).card ≤ (mask G I z).card * (mask G J z).card + 1
      rw [ha,hb,Nat.succ_mul,Nat.mul_succ]; omega
    change (∑ x ∈ I, (mask G J x).card) + p + q ≥ 26 at count
    intro x hx
    have tight : need x = miss x := by
      by_contra ne; have lt := sum_lt_sum lower ⟨x,hx,lt_of_le_of_ne (lower x hx) ne⟩; omega
    have separate : ∀ y ∈ mask G M x, y ∈ J ∨ y = z := by
      intro y hy
      have ym := (mem_inter.mp hy).2; rw [← split] at ym
      rcases mem_union.mp ym with h|h
      · exact Or.inl ((mem_union.mp h).resolve_left (fun yi => ii x hx y yi ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)))
      · exact Or.inr (mem_singleton.mp h)
    have jm : J ⊆ M := fun y jy => split ▸ mem_union_left _ (mem_union_right _ jy)
    by_cases e : G.Adj z x
    · have subJ : mask G J x ⊆ J \ mask G J z := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2,
        fun hz => disjoint_left.mp (mask_disjoint G ht J e) hz hy⟩
      have jc := card_sdiff_of_subset (show mask G J z ⊆ J from inter_subset_right)
      have k := eq x hx; simp only [need,e,if_true] at tight
      have same := eq_of_subset_of_card_le subJ (show (J \ mask G J z).card ≤ (mask G J x).card by dsimp [q] at tight; omega)
      right; ext y; constructor
      · intro hy; rcases separate y hy with j|rfl
        · exact mem_insert_of_mem (same ▸ (mem_inter.mpr ⟨(mem_inter.mp hy).1,j⟩ : y ∈ mask G J x))
        · exact mem_insert_self _ _
      · intro hy; rcases mem_insert.mp hy with rfl|h
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,zm⟩
        · rw [← same] at h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,jm (mem_inter.mp h).2⟩
    · have k := eq x hx; simp only [need,e,if_false] at tight
      have same := eq_of_subset_of_card_le (show mask G J x ⊆ J from inter_subset_right) (show J.card ≤ (mask G J x).card by omega)
      left; ext y; constructor
      · intro hy; exact (separate y hy).resolve_right fun yz => e ((G.mem_neighborFinset _ _).mp (yz ▸ (mem_inter.mp hy).1)).symm
      · intro jy
        have h : y ∈ mask G J x := by rw [same]; exact jy
        exact mem_inter.mpr ⟨(mem_inter.mp h).1,jm jy⟩
  have leftRows := rows P Q p5 q5 ip parts xp yp m
  have rightRows := rows Q P q5 p5 iq (by rwa [union_comm Q P]) yp xp flip
  let choices : Finset (Finset V) := {Q,insert z (Q \ Y),P,insert z (P \ X),mask G M z}
  have subchoices : M.image (fun v => mask G M v) ⊆ choices := by
    intro n hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn; rw [← parts] at hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with px|qx
      · rcases leftRows x px with eq|eq <;> simp [choices,Y,eq]
      · rcases rightRows x qx with eq|eq <;> simp [choices,X,eq]
    · rw [mem_singleton.mp h]; simp [choices]
  apply (card_le_card subchoices).trans
  dsimp only [choices]
  calc
    _ ≤ _ := card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
    _ ≤ 5 := by have := card_insert_le (insert z (P \ X)) ({mask G M z} : Finset (Finset V)); simp only [card_singleton] at this; omega

/-- Eleven vertices with independence number at most five and 26 edges
in a triangle-free graph have at most five different internal neighborhoods. -/
theorem eleven_dense_masks (ht : G.CliqueFree 3) (M : Finset V) (size : M.card = 11)
    (edges : (∑ v ∈ M, (mask G M v).card) = 52)
    (α : ∀ I ⊆ M, Independent G I → I.card ≤ 5) :
    (M.image (fun v => mask G M v)).card ≤ 5 :=
  eleven_dense_masks_ge G ht M size edges.ge α


/-- If C is independent and the vertices in F are joined only to C, then
the residual neighborhood of x in M determines its full neighborhood in
a maximal triangle-free graph. -/
private theorem independent_core_image_types (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (C F M : Finset V) (ic : Independent G C) (rem : Cᶜ = F ∪ M)
    (support : ∀ f ∈ F, G.neighborFinset f ⊆ C) :
    (univ.image (fun x => G.neighborFinset x)).card ≤ (C.image (fun x => G.neighborFinset x)).card + 1 + (M.image (fun x => mask G M x)).card := by
  classical
  let N := fun x => G.neighborFinset x
  let actual (S : Finset V) := S.image N
  let lift (W : Finset V) := W ∪ C.filter (fun v => Disjoint W (N v))
  have mc : M ⊆ Cᶜ := rem ▸ subset_union_right
  have fc : F ⊆ Cᶜ := rem ▸ subset_union_left
  have fullCore (f) (ff : f ∈ F) : N f = C :=
    complete_to_independent G sat ic (mem_compl.mp (fc ff)) (support f ff)
  have out {x w} (xm : x ∈ M) (wx : w ∈ N x) (nc : w ∉ C) : w ∈ M := by
    have h : w ∈ Cᶜ := mem_compl.mpr nc
    rw [rem] at h
    exact (mem_union.mp h).resolve_left fun wf => mem_compl.mp (mc xm)
      (support w wf ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp wx).symm))
  have ids (x) (xm : x ∈ M) : N x = lift (mask G M x) := by
    ext v; constructor
    · intro vx; by_cases vc : v ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨vc,disjoint_left.mpr fun _ t n =>
          neighbor_independent G sat.prop x v _ vx (mem_inter.mp t).1 ((G.mem_neighborFinset _ _).mp n)⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨vx,out xm vx vc⟩)
    · intro vL; rcases mem_union.mp vL with vm|vC
      · exact (mem_inter.mp vm).1
      obtain ⟨vc,ds⟩ := mem_filter.mp vC
      by_contra no
      have ne : x ≠ v := fun eq => mem_compl.mp (mc xm) (eq ▸ vc)
      obtain ⟨s,ix,iv,cx,cv⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne (fun e => no ((G.mem_neighborFinset _ _).mpr e))
      have one : s.card = 1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
      obtain ⟨w,rfl⟩ := card_eq_one.mp one
      have wx := (G.mem_neighborFinset _ _).mpr (cx.1 (by simp) (by simp) (by simpa using ix) : G.Adj x w)
      have wv := (G.mem_neighborFinset _ _).mpr (cv.1 (by simp) (by simp) (by simpa using iv) : G.Adj v w)
      exact disjoint_left.mp ds (mem_inter.mpr ⟨wx,out xm wx (fun wc => ic v vc w wc ((G.mem_neighborFinset _ _).mp wv))⟩) wv
  have residual : actual M ⊆ (M.image (fun v => mask G M v)).image lift := by
    intro t h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; rw [ids x hx]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  have r := (card_le_card residual).trans card_image_le
  have one : actual F ⊆ {C} := by
    intro t h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h; exact mem_singleton.mpr (fullCore f hf)
  have o := card_le_card one; rw [card_singleton] at o
  have h : C ∪ (F ∪ M) = univ := by rw [← rem,union_compl]
  have all : actual univ = actual C ∪ (actual F ∪ actual M) := by dsimp only [actual]; conv_lhs => rw [← h]; simp only [image_union]
  change (actual univ).card ≤ _
  rw [all]
  have a := card_union_le (actual C) (actual F ∪ actual M); have b := card_union_le (actual F) (actual M)
  change _ ≤ (actual C).card + 1 + _
  omega

private theorem independent_core_types (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (C F M : Finset V) (ic : Independent G C) (rem : Cᶜ = F ∪ M)
    (support : ∀ f ∈ F, G.neighborFinset f ⊆ C) :
    (univ.image (fun x => G.neighborFinset x)).card ≤ C.card + 1 + (M.image (fun x => mask G M x)).card := by
  exact (independent_core_image_types G sat C F M ic rem support).trans
    (Nat.add_le_add_right (Nat.add_le_add_right card_image_le 1) _)

/-- Under the fourteen-neighborhood assumption in H3, the residual graph
has twelve vertices if all lows see a high, and ten otherwise. -/
theorem seven_residual_types_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ (∑ x ∈ M, (mask G M x).card) = 52) ∨
      (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) := by
  classical
  intro A F K M
  obtain ⟨k1,lb,ub,twins,edges,_,α⟩ := seven_common_core_89 G sat order cap mass seven bad
  change K.card ≤ 1 at k1
  change 3 + K.card ≤ F.card at lb
  change F.card ≤ 4 at ub
  change ∀ f ∈ F, G.neighborFinset f = A ∪ K at twins
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 52 at edges
  change A.card = 7 at seven
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have da (v) (av : v ∈ A) : G.degree v = 9 := (mem_filter.mp av).2
  have lowN {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun _ n => mem_compl.mpr fun h =>
    ia a ha _ h ((G.mem_neighborFinset _ _).mp n)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have fl : F ⊆ Aᶜ := fun _ hf => lowN ha ((mem_filter.mp hf).2 a ha)
  have kl : K ⊆ Aᶜ := sdiff_subset
  have fk : Disjoint F K := disjoint_left.mpr fun f hf hk => (mem_sdiff.mp hk).2
    (mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hf).2 a ha⟩)
  have mc := card_sdiff_of_subset (union_subset fl kl)
  change M.card = _ at mc
  rw [card_compl,order,seven,card_union_of_disjoint fk] at mc
  by_cases empty : K = ∅
  · have k0 : K.card = 0 := by rw [empty,card_empty]
    rw [empty,sum_empty,mul_zero,add_zero] at edges
    left; suffices F.card ≠ 4 by exact ⟨empty,by omega,by omega,edges⟩
    intro four
    have eleven : M.card = 11 := by omega
    have nf (f) (hf : f ∈ F) : G.neighborFinset f = A := by simpa [empty] using twins f hf
    have ml : M ⊆ Aᶜ := sdiff_subset
    have fm : Disjoint F M := disjoint_left.mpr fun f hf hm => (mem_sdiff.mp hm).2 (mem_union_left _ hf)
    have fi : Independent G F := fun x hx y hy => neighbor_independent G sat.prop a x y
      ((mem_filter.mp hx).2 a ha) ((mem_filter.mp hy).2 a ha)
    have avoid {f x} (hf : f ∈ F) (hx : x ∈ M) (e : G.Adj f x) : False := by
      have n := (G.mem_neighborFinset _ _).mpr e; rw [nf f hf] at n; exact mem_compl.mp (ml hx) n
    have boundI (Z : Finset V) (sub : Z ⊆ M) (iz : Independent G Z) : Z.card ≤ 5 := by
      have ind : Independent G (F ∪ Z) := by
        intro x hx y hy; rcases mem_union.mp hx with fx|zx <;> rcases mem_union.mp hy with fy|zy
        · exact fi _ fx _ fy
        · exact avoid fx (sub zy)
        · exact fun e => avoid fy (sub zx) e.symm
        · exact iz _ zx _ zy
      have h := α _ ind
      rw [card_union_of_disjoint (fm.mono_right sub),four] at h; omega
    have five := eleven_dense_masks G sat.prop M eleven edges boundI
    have rem : Aᶜ = F ∪ M := by
      change Aᶜ = F ∪ (Aᶜ \ (F ∪ K))
      rw [empty,union_empty,union_sdiff_of_subset fl]
    have n := independent_core_types G sat A F M ia rem (fun f hf => (nf f hf).subset)
    clear * - n five seven types; omega
  · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    exact Or.inr ⟨by omega,by omega,by omega⟩

omit [Fintype V] in
private theorem exact_from_upper_counts (M A : Finset V) (H L : V → Finset V)
    (hs : ∀ x ∈ M, H x ⊆ A) (ls : ∀ x ∈ M, L x ⊆ A)
    (counts : ∀ P ⊆ A, (M.filter fun x => P ⊆ H x).card = (M.filter fun x => P ⊆ L x).card)
    (P : Finset V) (pa : P ⊆ A) :
    (M.filter fun x => H x = P).card = (M.filter fun x => L x = P).card := by
  classical
  let cell (F : V → Finset V) (S T : Finset V) := M.filter fun x => S ⊆ F x ∧ Disjoint T (F x)
  have cut (F : V → Finset V) (S T : Finset V) (a : V) :
      (cell F (insert a S) T).card + (cell F S (insert a T)).card = (cell F S T).card := by
    have yes : (cell F S T).filter (fun x => a ∈ F x) = cell F (insert a S) T := by
      ext; simp [cell,insert_subset_iff]; tauto
    have no : (cell F S T).filter (fun x => a ∉ F x) = cell F S (insert a T) := by
      ext; simp [cell,disjoint_insert_left]; tauto
    rw [← yes,← no]; exact card_filter_add_card_filter_not _
  have eqn (T : Finset V) (ta : T ⊆ A) (S : Finset V) (sa : S ⊆ A) : (cell H S T).card = (cell L S T).card := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa [cell] using counts S sa
    | @insert a T fresh ih =>
      have sub := (insert_subset_iff.mp ta)
      have h := ih sub.2 S sa
      have add := ih sub.2 (insert a S) (insert_subset sub.1 sa)
      have hl := cut H S T a; have hr := cut L S T a
      omega
  have pure (F : V → Finset V) (sub : ∀ x ∈ M, F x ⊆ A) :
      cell F P (A \ P) = M.filter (fun x => F x = P) := by
    ext x; simp only [cell,mem_filter]
    apply and_congr_right; intro xm
    constructor
    · rintro ⟨pf,dis⟩
      apply Subset.antisymm _ pf
      intro z hz; by_contra zp; exact disjoint_left.mp dis (mem_sdiff.mpr ⟨sub x xm hz,zp⟩) hz
    · rintro e; rw [e]; exact ⟨Subset.rfl,disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)⟩
  have e := eqn (A \ P) sdiff_subset P pa
  rwa [pure H hs,pure L ls] at e

private theorem complementary_of_tight_core (ht : G.CliqueFree 3)
    (A : Finset V) (ia : Independent G A)
    (degree : ∀ a ∈ A, G.degree a = 9)
    (α : ∀ T, Independent G T → T.card ≤ 9) :
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    M.card + 2 * F.card = 18 →
    (A.biUnion (fun a => G.neighborFinset a)).card + F.card = 18 →
    ∀ P ⊆ A, (M.filter fun x => mask G A x = P).card = (M.filter fun x => mask G A x = A \ P).card := by
  classical
  intro F K M sizes top P pa
  let S (a : V) := G.neighborFinset a
  have sz (a) (ha : a ∈ A) : (S a).card = 9 := (G.card_neighborFinset_eq_degree a).trans (degree a ha)
  have ind (a : V) : Independent G (S a) := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have bl : A.biUnion S ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  change familyScore S A = 18 at top
  have scores (J : Finset V) (ja : J ⊆ A) (jne : J.Nonempty) : familyScore S J = 18 := by
    have lo := maximum_family G S J 9 (fun j hj => sz j (ja hj)) (fun j _ => ind j) α jne
    have mono (T : Finset V) (ta : T ⊆ A) : familyScore S J ≤ familyScore S (J ∪ T) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T fresh ih =>
        have sub := insert_subset_iff.mp ta
        rw [union_insert]
        exact (ih sub.2).trans (family_step G S (J ∪ T) j 9 (sz j sub.1) (ind j) (fun i _ => ind i)
          α (jne.mono subset_union_left))
    have hi := mono A Subset.rfl
    rw [union_eq_right.mpr ja,top] at hi; omega
  let H (x : V) := mask G A x
  let L (x : V) := A \ H x
  have hs (x) (_ : x ∈ M) : H x ⊆ A := inter_subset_right
  have ls (x) (_ : x ∈ M) : L x ⊆ A := sdiff_subset
  have hits {x a} (aa : a ∈ A) : a ∈ H x ↔ x ∈ S a := by simp [H,mask,S,aa,G.adj_comm x a]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have bparts {x a} (aa : a ∈ A) (h : x ∈ S a) : x ∈ F ∪ M := by
    by_cases fx : x ∈ F
    · exact mem_union_left _ fx
    have bx : x ∈ A.biUnion S := mem_biUnion.mpr ⟨a,aa,h⟩
    exact mem_union_right _ (mem_sdiff.mpr ⟨bl bx,fun u => (mem_union.mp u).elim fx (fun k => (mem_sdiff.mp k).2 bx)⟩)
  have tall (J : Finset V) (ja : J ⊆ A) :
      (M.filter fun x => J ⊆ H x).card = (M.filter fun x => J ⊆ L x).card := by
    by_cases jne : J.Nonempty
    · obtain ⟨a,aj⟩ := jne
      let U := M.filter fun x => ∃ j ∈ J, x ∈ S j
      let I := M.filter fun x => J ⊆ H x
      have ue : J.biUnion S = F ∪ U := by
        ext x; constructor
        · intro h; obtain ⟨j,jh,hit⟩ := mem_biUnion.mp h
          rcases mem_union.mp (bparts (ja jh) hit) with f|m
          · exact mem_union_left _ f
          · exact mem_union_right _ (mem_filter.mpr ⟨m,j,jh,hit⟩)
        · intro h; rcases mem_union.mp h with f|u
          · exact mem_biUnion.mpr ⟨a,aj,(mem_filter.mp f).2 a (ja aj)⟩
          · exact mem_biUnion.mpr (mem_filter.mp u).2
      have ie : (univ.filter fun x => ∀ j ∈ J, x ∈ S j) = F ∪ I := by
        ext x; simp only [mem_filter,mem_univ,true_and]; constructor
        · intro h; rcases mem_union.mp (bparts (ja aj) (h a aj)) with f|m
          · exact mem_union_left _ f
          · exact mem_union_right _ (mem_filter.mpr ⟨m,fun j jh => (hits (ja jh)).mpr (h j jh)⟩)
        · intro h; rcases mem_union.mp h with f|i
          · exact fun j jh => (mem_filter.mp f).2 j (ja jh)
          · exact fun j jh => (hits (ja jh)).mp ((mem_filter.mp i).2 jh)
      have score := scores J ja ⟨a,aj⟩
      unfold familyScore at score
      rw [ue,ie,card_union_of_disjoint (fm.mono_right (show U ⊆ M from filter_subset _ _)),
        card_union_of_disjoint (fm.mono_right (show I ⊆ M from filter_subset _ _))] at score
      have ne : (M.filter fun x => J ⊆ L x) = M \ U := by
        ext x; constructor
        · intro h; obtain ⟨m,sub⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨m,fun u => by
            obtain ⟨j,jh,hit⟩ := (mem_filter.mp u).2
            exact (mem_sdiff.mp (sub jh)).2 ((hits (ja jh)).mpr hit)⟩
        · intro h; obtain ⟨m,out⟩ := mem_sdiff.mp h
          exact mem_filter.mpr ⟨m,fun j jh => mem_sdiff.mpr ⟨ja jh,fun e =>
            out (mem_filter.mpr ⟨m,j,jh,(hits (ja jh)).mp e⟩)⟩⟩
      rw [ne]
      have c := card_sdiff_of_subset (show U ⊆ M from filter_subset _ _)
      change I.card = _; omega
    · rw [not_nonempty_iff_eq_empty] at jne; simp [jne]
  have count := exact_from_upper_counts M A H L hs ls tall P pa
  have flip : (M.filter fun x => L x = P) = M.filter (fun x => H x = A \ P) := by
    ext x; simp only [mem_filter]; apply and_congr_right; intro mx
    constructor
    · intro h; rw [← h]; exact (Finset.sdiff_sdiff_eq_self (hs x mx)).symm
    · intro h; change A \ H x = P; rw [h,Finset.sdiff_sdiff_eq_self pa]
  rw [flip] at count
  exact count

/-- Every pattern of adjacency to the seven high vertices occurs as often in the
residual graph as its bitwise complement. -/
theorem seven_complementary_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    ∀ P ⊆ A, (M.filter fun x => mask G A x = P).card = (M.filter fun x => mask G A x = A \ P).card := by
  classical
  intro A F K M P pa
  obtain ⟨_,_,_,_,_,_,α⟩ := seven_common_core_89 G sat order cap mass seven bad
  have cases := seven_residual_types_89 G sat order cap mass seven types bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  change A.card = 7 at seven
  have sizes : M.card + 2*F.card = 18 := by rcases cases with ⟨_,f,m,_⟩|⟨_,f,m⟩ <;> omega
  let S (a : V) := G.neighborFinset a
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have sz (a) (ha : a ∈ A) : (S a).card = 9 := (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
  have ind (a : V) : Independent G (S a) := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have bl : A.biUnion S ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  have all := card_sdiff_of_subset bl
  change K.card = Aᶜ.card - (A.biUnion S).card at all
  have le := card_le_card bl
  have ac : Aᶜ.card = 15 := by rw [card_compl,order,seven]
  have top : familyScore S A = 18 := by
    change (A.biUnion S).card + F.card = 18
    rcases cases with ⟨k,_,_,_⟩|⟨_,_,_⟩ <;> first | rw [k,card_empty] at all; omega | omega
  exact complementary_of_tight_core G sat.prop A ia (fun a ha => (mem_filter.mp ha).2) α sizes top P pa

private noncomputable def orient (A : Finset V) (a : V) (P : Finset V) : Finset V :=
  if a ∈ P then P else A \ P

private noncomputable def sepBit (P Q : Finset V) : ℕ := if Disjoint P Q then 1 else 0

private noncomputable def block (A P Q : Finset V) : ℕ :=
  sepBit P Q + sepBit P (A \ Q) + sepBit (A \ P) Q + sepBit (A \ P) (A \ Q)

omit [Fintype V] in
private theorem block_small (A P Q : Finset V) {a : V} (ap : a ∈ P) (aq : a ∈ Q)
    (ps : P ⊆ A) (qs : Q ⊆ A) (pp : P ≠ A) (qp : Q ≠ A) :
    block A P Q ≤ 1 + (if P = Q then 1 else 0) := by
  classical
  have first : ¬ Disjoint P Q := fun d => disjoint_left.mp d ap aq
  have inc {B C : Finset V} (ba : B ⊆ A) (d : Disjoint B (A \ C)) : B ⊆ C := by
    intro x bx; by_contra cx; exact disjoint_left.mp d bx (mem_sdiff.mpr ⟨ba bx,cx⟩)
  have clash {B C : Finset V} (bc : B ⊆ C) (ca : C ⊆ A) (proper : C ≠ A) :
      ¬ Disjoint (A \ B) (A \ C) := by
    have miss : ¬ A ⊆ C := fun s => proper (Subset.antisymm ca s)
    obtain ⟨x,ax,cx⟩ := not_subset.mp miss
    exact fun h => disjoint_left.mp h (mem_sdiff.mpr ⟨ax,fun bx => cx (bc bx)⟩) (mem_sdiff.mpr ⟨ax,cx⟩)
  by_cases h : Disjoint P (A \ Q)
  · have l := inc ps h
    have no := clash l qs qp
    by_cases k : Disjoint (A \ P) Q
    · have e := Subset.antisymm l (inc qs k.symm); simp only [block,sepBit,if_neg first,if_pos h,if_pos k,if_neg no,if_pos e]; decide
    · simp [block,sepBit,first,h,k,no]
  · by_cases k : Disjoint (A \ P) Q
    · have no := (clash (inc qs k.symm) ps pp)
      have n : ¬ Disjoint (A \ P) (A \ Q) := fun d => no d.symm
      simp [block,sepBit,first,h,k,n]
    · simp only [block,sepBit,if_neg first,if_neg h,if_neg k,zero_add]; split <;> omega

private theorem orient_properties (M A : Finset V) (H : V → Finset V) (a : V) (aa : a ∈ A)
    (sub : ∀ x ∈ M, H x ⊆ A) (non : ∀ x ∈ M, (H x).Nonempty) (proper : ∀ x ∈ M, H x ≠ A) :
    ∀ P ∈ M.image (fun x => orient A a (H x)), a ∈ P ∧ P ⊆ A ∧ P ≠ A := by
  classical
  intro P hp; obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  by_cases ax : a ∈ H x
  · simpa [orient,ax] using And.intro ax (And.intro (sub x hx) (proper x hx))
  · obtain ⟨v,hv⟩ := non x hx
    have ne : A \ H x ≠ A := fun e => (mem_sdiff.mp (show v ∈ A \ H x from by rw [e]; exact sub x hx hv)).2 hv
    simpa [orient,ax] using And.intro (mem_sdiff.mpr ⟨aa,ax⟩) (And.intro (show A \ H x ⊆ A from sdiff_subset) ne)

omit [Fintype V] in
private theorem paired_sum (M A : Finset V) (H : V → Finset V) (a : V) (aa : a ∈ A)
    (sub : ∀ x ∈ M, H x ⊆ A)
    (balance : ∀ P ⊆ A, (M.filter (fun x => H x = P)).card = (M.filter (fun x => H x = A \ P)).card)
    (f : Finset V → ℕ) :
    let C := M.image (fun x => orient A a (H x))
    let w (P : Finset V) := (M.filter (fun x => H x = P)).card
    (∑ x ∈ M, f (H x)) = ∑ P ∈ C, w P * (f P + f (A \ P)) := by
  classical
  intro C w
  have b := sum_fiberwise_of_maps_to (s := M) (t := C)
    (g := fun x => orient A a (H x)) (fun x hx => mem_image_of_mem _ hx) (fun x => f (H x))
  rw [← b]; apply sum_congr rfl
  intro P hp
  obtain ⟨i,hi,eq⟩ := mem_image.mp hp
  have ps : P ⊆ A := by rw [← eq]; unfold orient; split <;> first | exact sub i hi | exact sdiff_subset
  have ap : a ∈ P := by rw [← eq]; unfold orient; split <;> first | assumption | exact mem_sdiff.mpr ⟨aa,by assumption⟩
  have an : a ∉ A \ P := fun h => (mem_sdiff.mp h).2 ap
  have splitP : M.filter (fun x => orient A a (H x) = P) =
      M.filter (fun x => H x = P) ∪ M.filter (fun x => H x = A \ P) := by
    ext x; simp only [mem_filter,mem_union]; constructor
    · rintro ⟨mx,e⟩; by_cases ax : a ∈ H x
      · exact Or.inl ⟨mx,by simpa [orient,ax] using e⟩
      · have k : A \ H x = P := by simpa [orient,ax] using e
        exact Or.inr ⟨mx,by rw [← k,Finset.sdiff_sdiff_eq_self (sub x mx)]⟩
    · rintro (⟨mx,e⟩|⟨mx,e⟩)
      · exact ⟨mx,by simp [orient,e,ap]⟩
      · exact ⟨mx,by simp [orient,e,an,Finset.sdiff_sdiff_eq_self ps]⟩
  have dis : Disjoint (M.filter fun x => H x = P) (M.filter fun x => H x = A \ P) := by
    apply Finset.disjoint_left.mpr; intro x pos neg
    have e := (mem_filter.mp pos).2.symm.trans (mem_filter.mp neg).2
    exact an (e ▸ ap)
  have pos (x) (hx : x ∈ M.filter (fun y => H y = P)) : f (H x) = f P := congrArg f (mem_filter.mp hx).2
  have neg (x) (hx : x ∈ M.filter (fun y => H y = A \ P)) : f (H x) = f (A \ P) := congrArg f (mem_filter.mp hx).2
  rw [splitP,sum_union dis,sum_congr rfl pos,sum_congr rfl neg,sum_const,sum_const,← balance P ps]
  simp [w,Nat.mul_add]

omit [Fintype V] in
private theorem paired_disjoint_count (M A : Finset V) (H : V → Finset V) (a : V) (aa : a ∈ A)
    (sub : ∀ x ∈ M, H x ⊆ A)
    (balance : ∀ P ⊆ A, (M.filter (fun x => H x = P)).card =
      (M.filter (fun x => H x = A \ P)).card) :
    let C := M.image (fun x => orient A a (H x))
    let w (P : Finset V) := (M.filter (fun x => H x = P)).card
    (∑ x ∈ M, ∑ y ∈ M, sepBit (H x) (H y)) = ∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q := by
  classical
  intro C w
  let D (P : Finset V) := ∑ y ∈ M, sepBit P (H y)
  have sums := paired_sum M A H a aa sub balance
  change (∑ x ∈ M, D (H x)) = _
  rw [sums D]; apply sum_congr rfl; intro P _
  have one := sums (fun T => sepBit P T)
  have two := sums (fun T => sepBit (A \ P) T)
  change D P = _ at one
  change D (A \ P) = _ at two
  rw [one,two,← sum_add_distrib,mul_sum]
  apply sum_congr rfl; intro Q _
  change w P * (w Q * (_ + _) + w Q * (_ + _)) = w P * w Q * block A P Q
  simp only [block,← Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

private theorem paired_capacity (ht : G.CliqueFree 3) (M A : Finset V) (a : V) (aa : a ∈ A)
    (non : ∀ x ∈ M, (mask G A x).Nonempty) (proper : ∀ x ∈ M, mask G A x ≠ A)
    (balance : ∀ P ⊆ A, (M.filter (fun x => mask G A x = P)).card =
      (M.filter (fun x => mask G A x = A \ P)).card) :
    let H := mask G A
    let C := M.image (fun x => orient A a (H x))
    let w (P : Finset V) := (M.filter (fun x => H x = P)).card
    let q := ∑ P ∈ C, w P
    M.card = 2*q ∧ (∀ P ∈ C, 0 < w P) ∧
      (∑ x ∈ M, (mask G M x).card) ≤ (∑ P ∈ C, ∑ Q ∈ C, w P * w Q * block A P Q) ∧
      (∑ P ∈ C, ∑ Q ∈ C, w P * w Q * block A P Q) ≤ q*q + ∑ P ∈ C, w P*w P := by
  classical
  intro H C w q
  have sub (v) (_ : v ∈ M) : H v ⊆ A := inter_subset_right
  have cols := orient_properties M A H a aa sub non proper
  have sums := paired_sum M A H a aa sub balance
  have n := sums (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,← sum_mul] at n
  refine ⟨by change M.card = q*(1+1) at n; omega,?_,?_,?_⟩
  · intro P hp
    obtain ⟨x,hx,e⟩ := mem_image.mp hp
    by_cases ax : a ∈ H x
    · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa [orient,ax] using e⟩⟩
    · have t : A \ H x = P := by simpa [orient,ax] using e
      have b := balance (H x) (sub x hx)
      change 0 < (M.filter (fun x => H x = P)).card
      rw [← t,← b]; exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  · let D (P : Finset V) := ∑ y ∈ M, sepBit P (H y)
    have row (x) (_ : x ∈ M) : (mask G M x).card ≤ D (H x) := by
      have e : M.filter (G.Adj x) = mask G M x := by ext; simp [mask,and_comm]
      rw [← e,← Nat.cast_id ((M.filter (G.Adj x)).card),← sum_boole]
      apply sum_le_sum; intro y _
      by_cases adj : G.Adj x y
      · simp [sepBit,adj,show Disjoint (H x) (H y) from mask_disjoint G ht A adj]
      · simp [adj]
    apply (sum_le_sum row).trans
    apply le_of_eq
    exact paired_disjoint_count M A H a aa sub balance
  · have row (P) (hp : P ∈ C) : (∑ Q ∈ C, w P*w Q*block A P Q) ≤ w P*q + w P*w P := by
      have each (Q) (hq : Q ∈ C) : w P*w Q*block A P Q ≤ w P*w Q + (if Q = P then w P*w Q else 0) := by
        have p := cols P hp; have v := cols Q hq
        have b := block_small A P Q p.1 v.1 p.2.1 v.2.1 p.2.2 v.2.2
        have k := Nat.mul_le_mul_left (w P*w Q) b
        by_cases e : Q = P
        · subst Q; simpa [Nat.mul_two] using k
        · simpa [e,Ne.symm e] using k
      have h := sum_le_sum each
      simpa [sum_add_distrib,← mul_sum,q,hp] using h
    have h := sum_le_sum row
    simpa only [sum_add_distrib,← sum_mul,show (∑ P ∈ C, w P) = q from rfl] using h

private theorem weight_shape {ι : Type*} [DecidableEq ι] (C : Finset ι) (w : ι → ℕ) (q : ℕ)
    (total : (∑ i ∈ C, w i) = q) (pos : ∀ i ∈ C, 0 < w i)
    (dense : (q = 6 ∧ 52 ≤ q*q + ∑ i ∈ C, w i*w i) ∨
      (q = 5 ∧ 36 ≤ q*q + ∑ i ∈ C, w i*w i)) :
    C.card ≤ 3 ∧ (C.card = 3 → ∃ i ∈ C, w i + 2 = q ∧ ∀ j ∈ C.erase i, w j = 1) := by
  classical
  let excess (i : ι) := w i - 1
  have each (i) (hi : i ∈ C) : excess i + 1 = w i := by have := pos i hi; dsimp [excess]; omega
  have h := sum_congr rfl each
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,total] at h
  have maxW (i) (hi : i ∈ C) : w i + C.card ≤ q+1 := by
    have l := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hi; have := each i hi; omega
  have squares (b : ℕ) (cap : ∀ i ∈ C, w i ≤ b) :
      (∑ i ∈ C, w i*w i) ≤ q + b*(q-C.card) := by
    have row (i) (hi : i ∈ C) : w i*w i ≤ w i + b*excess i := by
      have k := Nat.mul_le_mul_right (excess i) (cap i hi)
      have e : w i*w i = w i * (excess i+1) := congrArg (fun n => w i*n) (each i hi).symm
      rw [e,Nat.mul_succ]; omega
    have z := sum_le_sum row
    rw [sum_add_distrib,total,← mul_sum,show (∑ i ∈ C, excess i) = q-C.card by omega] at z
    exact z
  constructor
  · by_contra! four
    rcases dense with ⟨rfl,need⟩|⟨rfl,need⟩
    · have z := squares 3 (fun i hi => by have := maxW i hi; omega); omega
    · have z := squares 2 (fun i hi => by have := maxW i hi; omega); omega
  · intro three
    obtain ⟨i,hi,large⟩ : ∃ i ∈ C, q ≤ w i + 2 := by
      by_contra! no
      rcases dense with ⟨rfl,need⟩|⟨rfl,need⟩
      · have z := squares 3 (fun i hi => by have := no i hi; omega); omega
      · have z := squares 2 (fun i hi => by have := no i hi; omega); omega
    have eq := maxW i hi
    have rem := sum_erase_add C excess hi
    have ei := each i hi
    refine ⟨i,hi,by omega,?_⟩
    intro j hj; have z := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hj
    have := each j (mem_erase.mp hj).2; omega

private theorem middle_mask_properties (A : Finset V) :
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    let H := mask G A
    (∀ x ∈ M, (H x).Nonempty) ∧ (∀ x ∈ M, H x ≠ A) := by
  classical
  intro F K M H
  have non (x) (mx : x ∈ M) : (H x).Nonempty := by
    have nk : x ∉ K := fun k => (mem_sdiff.mp mx).2 (mem_union_right _ k)
    have existsH : x ∈ A.biUnion (fun a => G.neighborFinset a) := by
      by_contra h; exact nk (mem_sdiff.mpr ⟨(mem_sdiff.mp mx).1,h⟩)
    obtain ⟨j,jh,xj⟩ := mem_biUnion.mp existsH
    exact ⟨j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xj).symm,jh⟩⟩
  have proper (x) (mx : x ∈ M) : H x ≠ A := by
    intro eq
    have fx : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j jh => by
      have jx : j ∈ H x := by rw [eq]; exact jh
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp jx).1).symm⟩
    exact (mem_sdiff.mp mx).2 (mem_union_left _ fx)
  exact ⟨non,proper⟩

/-- Orient each complementary pair towards one fixed high vertex. At most three
different oriented masks occur. If there are three, two occur once on each side,
and the remaining one occurs four times or three times on each side. -/
theorem seven_column_bound_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    let H := mask G A
    ∀ a ∈ A, let C := M.image (fun x => orient A a (H x))
      let w (P : Finset V) := (M.filter (fun x => H x = P)).card
      let q := ∑ P ∈ C, w P
      M.card = 2*q ∧ (∀ P ∈ C, 0 < w P) ∧
      (∑ x ∈ M, (mask G M x).card) ≤ (∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q) ∧
      C.card ≤ 3 ∧ (C.card = 3 → ∃ P ∈ C, w P+2 = q ∧ ∀ Q ∈ C.erase P, w Q = 1) := by
  classical
  intro A F K M H a aa C w q
  have cases := seven_residual_types_89 G sat order cap mass seven types bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  obtain ⟨_,_,_,_,e,_,_⟩ := seven_common_core_89 G sat order cap mass seven bad
  change (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 52 at e
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  obtain ⟨size,pos,real,limit⟩ := paired_capacity G sat.prop M A a aa non proper
    (seven_complementary_89 G sat order cap mass seven types bad)
  change M.card = 2*q at size
  change ∀ P ∈ C, 0 < w P at pos
  change (∑ x ∈ M, (mask G M x).card) ≤ ∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q at real
  change _ ≤ q*q + ∑ P ∈ C, w P*w P at limit
  have low (x) (kx : x ∈ K) : G.degree x ≤ 8 := by
    have na := mem_compl.mp (mem_sdiff.mp kx).1
    have ne : G.degree x ≠ 9 := fun g => na (mem_filter.mpr ⟨mem_univ _,g⟩)
    have := cap x; omega
  have deg := sum_le_sum low
  rw [sum_const,Nat.nsmul_eq_mul] at deg
  have d := real.trans limit
  refine ⟨size,pos,real,weight_shape C w q rfl pos ?_⟩
  rcases cases with ⟨empty,_,twelve,ec⟩|⟨single,_,ten⟩
  · left; refine ⟨by omega,?_⟩
    change (∑ x ∈ M, (mask G M x).card) = 52 at ec; omega
  · right; exact ⟨by omega,by omega⟩

omit [Fintype V] in
private theorem opposite_or_same (A : Finset V) (a : V) {P Q : Finset V}
    (ps : P ⊆ A) (qs : Q ⊆ A) (eq : orient A a P = orient A a Q) : P = Q ∨ P = A \ Q := by
  classical
  by_cases ap : a ∈ P <;> by_cases aq : a ∈ Q <;> simp only [orient,ap,aq,if_true,if_false] at eq
  · exact Or.inl eq
  · exact Or.inr eq
  · right; rw [← eq,Finset.sdiff_sdiff_eq_self ps]
  · left; simpa only [Finset.sdiff_sdiff_eq_self ps,Finset.sdiff_sdiff_eq_self qs] using congrArg (fun X => A \ X) eq

omit [Fintype V] in
private theorem no_three_masks (A M : Finset V) (a : V) (H : V → Finset V)
    (sub : ∀ x ∈ M, H x ⊆ A) (non : ∀ x ∈ M, (H x).Nonempty)
    (few : (M.image (fun x => orient A a (H x))).card ≤ 2)
    {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M)
    (xy : Disjoint (H x) (H y)) (xz : Disjoint (H x) (H z)) (yz : Disjoint (H y) (H z)) : False := by
  classical
  let col v := orient A a (H v)
  have ne {i j k : V} (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M)
      (ij : Disjoint (H i) (H j)) (ik : Disjoint (H i) (H k)) (jk : Disjoint (H j) (H k)) :
      col i ≠ col j := by
    intro eq; rcases opposite_or_same A a (sub i hi) (sub j hj) eq with same|opp
    · obtain ⟨v,hv⟩ := non i hi
      exact disjoint_left.mp ij hv (same ▸ hv)
    · obtain ⟨v,hv⟩ := non k hk
      have vj := disjoint_left.mp jk.symm hv
      have vi : v ∈ H i := by rw [opp]; exact mem_sdiff.mpr ⟨sub k hk hv,vj⟩
      exact disjoint_left.mp ik vi hv
  exact (Nat.not_lt_of_ge few) (two_lt_card_iff.mpr ⟨col x,col y,col z,mem_image_of_mem _ hx,
    mem_image_of_mem _ hy,mem_image_of_mem _ hz,ne hx hy hz xy xz yz,ne hx hz hy xz xy yz.symm,
    ne hy hz hx yz xy.symm xz.symm⟩)

private theorem residual_adjacency_from_masks (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A F K M : Finset V) (a : V)
    (parts : ∀ x, x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M)
    (out : ∀ f ∈ F, ∀ x ∈ M, ¬ G.Adj f x)
    (non : ∀ x ∈ M, (mask G A x).Nonempty)
    (few : (M.image (fun x => orient A a (mask G A x))).card ≤ 2) :
    ∀ x ∈ M, ∀ y ∈ M, G.Adj x y ↔ Disjoint (mask G A x) (mask G A y) ∧ Disjoint (mask G K x) (mask G K y) := by
  classical
  intro x hx y hy
  let H := mask G A
  let U := mask G K
  have sub (v) (_ : v ∈ M) : H v ⊆ A := inter_subset_right
  refine ⟨fun adj => ⟨mask_disjoint G sat.prop A adj, mask_disjoint G sat.prop K adj⟩,?_⟩
  rintro ⟨dh,du⟩; by_contra no
  have ne : x ≠ y := by rintro rfl; obtain ⟨v,hv⟩ := non x hx; exact disjoint_left.mp dh hv hv
  obtain ⟨s,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne no
  have one : s.card = 1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  have xz : G.Adj x z := cx.1 (by simp) (by simp) (by simpa using ix)
  have yz : G.Adj y z := cy.1 (by simp) (by simp) (by simpa using iy)
  have nx := (G.mem_neighborFinset _ _).mpr xz
  have ny := (G.mem_neighborFinset _ _).mpr yz
  rcases parts z with az|fz|kz|mz
  · exact disjoint_left.mp dh (mem_inter.mpr ⟨nx,az⟩) (mem_inter.mpr ⟨ny,az⟩)
  · exact out z fz x hx xz.symm
  · exact disjoint_left.mp du (mem_inter.mpr ⟨nx,kz⟩) (mem_inter.mpr ⟨ny,kz⟩)
  · exact no_three_masks A M a H sub non few hx hy mz dh (mask_disjoint G sat.prop A xz) (mask_disjoint G sat.prop A yz)

private theorem low_types_from_masks (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A F K M : Finset V) (a : V)
    (parts : ∀ x, x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M)
    (out : ∀ f ∈ F, ∀ x ∈ M, ¬ G.Adj f x)
    (non : ∀ x ∈ M, (mask G A x).Nonempty)
    (few : (M.image (fun x => orient A a (mask G A x))).card ≤ 2)
    (Uset : Finset (Finset V)) (allowed : ∀ x ∈ M, mask G K x ∈ Uset) :
    (M.image (fun x => G.neighborFinset x)).card ≤
      (2 * (M.image (fun x => orient A a (mask G A x))).card) * Uset.card := by
  classical
  let H := mask G A
  let U := mask G K
  let C := M.image (fun x => orient A a (H x))
  have sub (x) (_ : x ∈ M) : H x ⊆ A := inter_subset_right
  have iff_dis {x y : V} (hx : x ∈ M) (hy : y ∈ M) :=
    residual_adjacency_from_masks G sat A F K M a parts out non few x hx y hy
  let L := C ∪ C.image (fun P => A \ P)
  let decode (p : Finset V × Finset V) := p.1 ∪ p.2 ∪ (M.filter fun y => Disjoint p.1 (H y) ∧ Disjoint p.2 (U y))
  have enc (x) (hx : x ∈ M) : G.neighborFinset x = decode (H x,U x) := by
    ext y; simp only [decode,mem_union,mem_filter]
    constructor
    · intro ny; rcases parts y with ay|fy|ky|my
      · exact Or.inl (Or.inl (mem_inter.mpr ⟨ny,ay⟩))
      · exact (out y fy x hx ((G.mem_neighborFinset _ _).mp ny).symm).elim
      · exact Or.inl (Or.inr (mem_inter.mpr ⟨ny,ky⟩))
      · exact Or.inr ⟨my,(iff_dis hx my).mp ((G.mem_neighborFinset _ _).mp ny)⟩
    · rintro ((hy|hy)|⟨my,ds⟩)
      · exact (mem_inter.mp hy).1
      · exact (mem_inter.mp hy).1
      · exact (G.mem_neighborFinset _ _).mpr ((iff_dis hx my).mpr ds)
  have pool : M.image (fun x => G.neighborFinset x) ⊆ (L ×ˢ Uset).image decode := by
    intro T hT; obtain ⟨x,hx,rfl⟩ := mem_image.mp hT; rw [enc x hx]
    apply mem_image_of_mem; apply mem_product.mpr; refine ⟨?_,allowed x hx⟩
    have h : orient A a (H x) ∈ C := mem_image_of_mem _ hx
    by_cases ax : a ∈ H x
    · exact mem_union_left _ (by simpa [orient,ax] using h)
    · have cc : A \ H x ∈ C := by simpa [orient,ax] using h
      exact mem_union_right _ (mem_image.mpr ⟨_,cc,Finset.sdiff_sdiff_eq_self (sub x hx)⟩)
  have cl := card_union_le C (C.image (fun P => A \ P))
  have ci : (C.image (fun P => A \ P)).card ≤ C.card := card_image_le
  have lm : L.card ≤ 2*C.card := by dsimp only [L]; omega
  exact (card_le_card pool).trans (card_image_le.trans (by simpa only [card_product] using
    (show L.card * Uset.card ≤ 2*C.card * Uset.card from Nat.mul_le_mul_right _ lm)))

private theorem few_low_types (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A F K M : Finset V) (a : V)
    (parts : ∀ x, x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M)
    (out : ∀ f ∈ F, ∀ x ∈ M, ¬ G.Adj f x)
    (non : ∀ x ∈ M, (mask G A x).Nonempty)
    (few : (M.image (fun x => orient A a (mask G A x))).card ≤ 2) :
    (M.image (fun x => G.neighborFinset x)).card ≤
      (2 * (M.image (fun x => orient A a (mask G A x))).card) * 2^K.card := by
  simpa only [card_powerset] using low_types_from_masks G sat A F K M a parts out non few K.powerset
    (fun _ _ => mem_powerset.mpr inter_subset_right)

private theorem high_row_count (A F K M : Finset V) (a : V)
    (parts : ∀ x, x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M)
    (ind : Independent G A) (full : ∀ x ∈ A, ∀ f ∈ F, G.Adj x f)
    (void : ∀ x ∈ A, ∀ k ∈ K, ¬ G.Adj x k) :
    let H := mask G A
    let C := M.image (fun y => orient A a (H y))
    (A.image (fun x => G.neighborFinset x)).card ≤
      (A.image (fun x => C.filter (fun P => x ∈ P))).card := by
  classical
  intro H C
  let row (x : V) := C.filter (fun P => x ∈ P)
  let decode (R : Finset (Finset V)) := F ∪ M.filter (fun y =>
    if a ∈ H y then orient A a (H y) ∈ R else orient A a (H y) ∉ R)
  have memrow {x y : V} (ax : x ∈ A) (my : y ∈ M) :
      (if a ∈ H y then orient A a (H y) ∈ row x else orient A a (H y) ∉ row x) ↔ G.Adj x y := by
    have col : orient A a (H y) ∈ C := mem_image_of_mem _ my
    have h : x ∈ H y ↔ G.Adj x y := by simp [H,mask,ax,G.adj_comm y x]
    by_cases ay : a ∈ H y
    · have c : H y ∈ C := by simpa [orient,ay] using col
      simpa only [if_pos ay,row,mem_filter,orient,c,true_and] using h
    · have c : A \ H y ∈ C := by simpa [orient,ay] using col
      simpa only [if_neg ay,row,mem_filter,orient,c,true_and,mem_sdiff,ax,not_not] using h
  have pool : A.image (fun x => G.neighborFinset x) ⊆ (A.image row).image decode := by
    intro S hs; obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    apply mem_image.mpr; refine ⟨row x,mem_image_of_mem _ hx,?_⟩
    ext y; simp only [decode,mem_union,mem_filter,G.mem_neighborFinset]; constructor
    · rintro (fy|⟨my,e⟩)
      · exact full x hx y fy
      · exact (memrow hx my).mp e
    · intro adj; rcases parts y with ay|fy|ky|my
      · exact (ind x hx y ay adj).elim
      · exact Or.inl fy
      · exact (void x hx y ky adj).elim
      · exact Or.inr ⟨my,(memrow hx my).mpr adj⟩
  exact (card_le_card pool).trans card_image_le

omit [Fintype V] in
private theorem shattered_block (A : Finset V) (C : Finset (Finset V))
    (rows : A.image (fun x => C.filter (fun P => x ∈ P)) = C.powerset)
    {P Q : Finset V} (p : P ∈ C) (q : Q ∈ C) (ne : P ≠ Q) : block A P Q = 0 := by
  classical
  have real (T : Finset (Finset V)) (t : T ⊆ C) :
      ∃ x ∈ A, (x ∈ P ↔ P ∈ T) ∧ (x ∈ Q ↔ Q ∈ T) := by
    have hit : T ∈ A.image (fun x => C.filter (fun S => x ∈ S)) := by rw [rows]; exact mem_powerset.mpr t
    obtain ⟨x,ax,e⟩ := mem_image.mp hit
    exact ⟨x,ax,by rw [← e]; simp [p],by rw [← e]; simp [q]⟩
  obtain ⟨x,_,xp,xq⟩ := real C Subset.rfl
  have pp : ¬ Disjoint P Q := fun d => disjoint_left.mp d (xp.mpr p) (xq.mpr q)
  obtain ⟨y,ay,yp,yq⟩ := real {P} (singleton_subset_iff.mpr p)
  have pn : ¬ Disjoint P (A \ Q) := fun d => disjoint_left.mp d (yp.mpr (mem_singleton_self _))
    (mem_sdiff.mpr ⟨ay,fun h => ne (mem_singleton.mp (yq.mp h)).symm⟩)
  obtain ⟨z,az,zp,zq⟩ := real {Q} (singleton_subset_iff.mpr q)
  have np : ¬ Disjoint (A \ P) Q := fun d => disjoint_left.mp d
    (mem_sdiff.mpr ⟨az,fun h => ne (mem_singleton.mp (zp.mp h))⟩) (zq.mpr (mem_singleton_self _))
  obtain ⟨v,av,vp,vq⟩ := real ∅ (empty_subset _)
  have nn : ¬ Disjoint (A \ P) (A \ Q) := fun d => disjoint_left.mp d
    (mem_sdiff.mpr ⟨av,fun h => notMem_empty _ (vp.mp h)⟩) (mem_sdiff.mpr ⟨av,fun h => notMem_empty _ (vq.mp h)⟩)
  simp [block,sepBit,pp,pn,np,nn]

omit [Fintype V] in
private theorem two_column_capacity (A : Finset V) (C : Finset (Finset V)) (w : Finset V → ℕ)
    (a : V) (cols : ∀ P ∈ C, a ∈ P ∧ P ⊆ A ∧ P ≠ A)
    (few : C.card = 2) (rows : A.image (fun x => C.filter (fun P => x ∈ P)) = C.powerset)
    (total : ∑ P ∈ C, w P = 5) (pos : ∀ P ∈ C, 0 < w P) :
    (∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q) ≤ 34 := by
  classical
  obtain ⟨P,Q,ne,e⟩ := card_eq_two.mp few
  have p : P ∈ C := by simp [e]
  have q : Q ∈ C := by simp [e]
  have xp := cols P p
  have xq := cols Q q
  have dp := block_small A P P xp.1 xp.1 xp.2.1 xp.2.1 xp.2.2 xp.2.2
  have dq := block_small A Q Q xq.1 xq.1 xq.2.1 xq.2.1 xq.2.2 xq.2.2
  have b := shattered_block A C rows p q ne
  have c := shattered_block A C rows q p ne.symm
  simp only [e,sum_pair ne,b,c,mul_zero,zero_add,add_zero] at total ⊢
  have t := Nat.add_le_add (Nat.mul_le_mul_left (w P*w P) dp) (Nat.mul_le_mul_left (w Q*w Q) dq)
  apply t.trans
  have pp := pos P p; have qq := pos Q q
  have cases : (w P = 1 ∧ w Q = 4) ∨ (w P = 2 ∧ w Q = 3) ∨ (w P = 3 ∧ w Q = 2) ∨
      (w P = 4 ∧ w Q = 1) := by omega
  rcases cases with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> simp [i,j]

/-- In the seven-high case of the 89-edge obstruction, exactly three complementary
pairs of high-neighbor masks occur. Two pairs have singleton fibers. Each side of
the third pair contains four vertices when all lows meet a high, and three otherwise. -/
theorem seven_three_columns_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    let H := mask G A
    ∀ a ∈ A, let C := M.image (fun x => orient A a (H x))
      let w (P : Finset V) := (M.filter (fun x => H x = P)).card
      C.card = 3 ∧ ∃ P ∈ C, w P = (if K = ∅ then 4 else 3) ∧ ∀ Q ∈ C.erase P, w Q = 1 := by
  classical
  intro A F K M H a aa C w
  obtain ⟨size,pos,real,upper,shape⟩ := seven_column_bound_89 G sat order cap mass seven types bad a aa
  let q := ∑ P ∈ C, w P
  change M.card = 2*q at size
  change ∀ P ∈ C, 0 < w P at pos
  change (∑ x ∈ M, (mask G M x).card) ≤ ∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q at real
  change C.card ≤ 3 at upper
  change C.card = 3 → ∃ P ∈ C, w P+2=q ∧ ∀ Q ∈ C.erase P, w Q = 1 at shape
  have cases := seven_residual_types_89 G sat order cap mass seven types bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  have three : C.card = 3 := by
    by_contra notThree
    have few : C.card ≤ 2 := by omega
    obtain ⟨_,_,_,twins,edges,_,_⟩ := seven_common_core_89 G sat order cap mass seven bad
    change ∀ f ∈ F, G.neighborFinset f = A ∪ K at twins
    change (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 52 at edges
    obtain ⟨non,proper⟩ := middle_mask_properties G A
    have parts (x) : x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M := by
      by_cases ha : x ∈ A; · exact Or.inl ha
      by_cases hf : x ∈ F; · exact Or.inr (Or.inl hf)
      by_cases hk : x ∈ K; · exact Or.inr (Or.inr (Or.inl hk))
      exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr ha,by simpa [mem_union] using And.intro hf hk⟩)))
    have out (f) (hf : f ∈ F) (x) (hx : x ∈ M) : ¬ G.Adj f x := by
      intro fx; have nx := (G.mem_neighborFinset _ _).mpr fx; rw [twins f hf] at nx
      rcases mem_union.mp nx with ax|kx
      · exact mem_compl.mp (mem_sdiff.mp hx).1 ax
      · exact (mem_sdiff.mp hx).2 (mem_union_right _ kx)
    let actual (S : Finset V) := S.image (fun x => G.neighborFinset x)
    have mt := few_low_types G sat A F K M a parts out non few
    change (actual M).card ≤ 2*C.card*2^K.card at mt
    have ft : (actual F).card ≤ 1 := by
      have ss : actual F ⊆ {A ∪ K} := by
        intro T h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h; exact mem_singleton.mpr (twins f hf)
      simpa only [card_singleton] using card_le_card ss
    have kt : (actual K).card ≤ K.card := card_image_le
    have joined : actual univ ⊆ actual A ∪ actual F ∪ actual K ∪ actual M := by
      intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rcases parts x with h|h|h|h <;> simp only [mem_union]
      · exact Or.inl (Or.inl (Or.inl (mem_image_of_mem _ h)))
      · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ h)))
      · exact Or.inl (Or.inr (mem_image_of_mem _ h))
      · exact Or.inr (mem_image_of_mem _ h)
    have v := card_le_card joined
    have v1 := card_union_le (actual A) (actual F)
    have v2 := card_union_le (actual A ∪ actual F) (actual K)
    have v3 := card_union_le (actual A ∪ actual F ∪ actual K) (actual M)
    change 14 ≤ (actual univ).card at types
    rcases cases with ⟨empty,_,_,_⟩|⟨one,_,ten⟩
    · have ha : (actual A).card ≤ 7 := (show (actual A).card ≤ A.card from card_image_le).trans seven.le
      have kk : K.card = 0 := by simp [empty]
      simp only [kk,pow_zero,mul_one] at mt kt; omega
    · simp only [one,pow_one] at mt kt
      have many : 4 ≤ (actual A).card := by omega
      have ind : Independent G A := (obstruction_profile G sat.prop order cap bad).1
      have full (x) (hx : x ∈ A) (f) (hf : f ∈ F) : G.Adj x f :=
        (G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 x hx)
      have void (x) (hx : x ∈ A) (k) (hk : k ∈ K) (adj : G.Adj x k) : False :=
        (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset _ _).mpr adj⟩)
      let R := A.image (fun x => C.filter (fun P => x ∈ P))
      have hr := high_row_count G A F K M a parts ind full void
      change (actual A).card ≤ R.card at hr
      have sub : R ⊆ C.powerset := by
        intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact mem_powerset.mpr (filter_subset _ _)
      have up := card_le_card sub
      rw [card_powerset] at up
      have two : C.card = 2 := by
        by_contra no; have alts : C.card = 0 ∨ C.card = 1 := by omega
        rcases alts with e|e <;> rw [e] at up <;> omega
      have shattered : R = C.powerset := eq_of_subset_of_card_le sub (by rw [card_powerset,two]; omega)
      have cols := orient_properties M A H a aa (fun _ _ => inter_subset_right) non proper
      have ceiling := two_column_capacity A C w a cols two shattered (show q = 5 by omega) pos
      obtain ⟨u,ku⟩ := card_eq_one.mp one
      have hu : u ∈ K := by simp [ku]
      have low : G.degree u ≤ 8 := by
        have na := mem_compl.mp (mem_sdiff.mp hu).1
        have ne : G.degree u ≠ 9 := fun g => na (mem_filter.mpr ⟨mem_univ _,g⟩)
        have := cap u; omega
      simp only [ku,sum_singleton] at edges; omega
  obtain ⟨P,hp,e,rest⟩ := shape three
  refine ⟨three,P,hp,?_,rest⟩
  rcases cases with ⟨empty,_,twelve,_⟩|⟨one,_,ten⟩
  · rw [if_pos empty]; omega
  · have ne : K ≠ ∅ := fun h => by rw [h,card_empty] at one; omega
    rw [if_neg ne]; omega

private theorem counted_missing (ht : G.CliqueFree 3) (M A : Finset V) :
    let H := mask G A
    (∑ x ∈ M, ∑ y ∈ M, sepBit (H x) (H y)) =
      (∑ x ∈ M, (mask G M x).card) +
      ∑ x ∈ M, (M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card := by
  classical
  intro H; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
  have eq : M.filter (G.Adj x) = mask G M x := by ext; simp [mask,and_comm]
  rw [← eq,← Nat.cast_id ((M.filter (G.Adj x)).card),← sum_boole,
    ← Nat.cast_id ((M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card),← sum_boole,← sum_add_distrib]
  apply sum_congr rfl; intro y _
  by_cases adj : G.Adj x y
  · simp [sepBit,adj,show Disjoint (H x) (H y) from mask_disjoint G ht A adj]
  · simp [sepBit,adj]

/-- Among residual pairs with disjoint high neighborhoods, at most one undirected
edge can be missing. If some low vertex has no high neighbor, every such edge exists. -/
theorem seven_missing_edges_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    let H := mask G A
    (∑ x ∈ M, (M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card) ≤
      if K = ∅ then 2 else 0 := by
  classical
  intro A F K M H
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (by change A.card = 7 at seven; omega)
  let C := M.image (fun x => orient A a (H x))
  let w (P : Finset V) := (M.filter (fun x => H x = P)).card
  let q := ∑ P ∈ C, w P
  obtain ⟨three,P,hp,big,rest⟩ := seven_three_columns_89 G sat order cap mass seven types bad a aa
  change C.card = 3 at three
  change w P = (if K = ∅ then 4 else 3) at big
  change ∀ Q ∈ C.erase P, w Q = 1 at rest
  have squares : (∑ Q ∈ C, w Q*w Q) = w P*w P + 2 := by
    have e := sum_erase_add C (fun Q => w Q*w Q) hp
    have small : (∑ Q ∈ C.erase P, w Q*w Q) = ∑ _ ∈ C.erase P, 1 := by
      apply sum_congr rfl; intro Q h; simp [rest Q h]
    rw [small,sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hp,three] at e; omega
  have bal := seven_complementary_89 G sat order cap mass seven types bad
  obtain ⟨nh,prop⟩ := middle_mask_properties G A
  obtain ⟨sz,_,_,ceiling⟩ := paired_capacity G sat.prop M A a aa nh prop bal
  change M.card = 2*q at sz
  change (∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q) ≤ q*q + ∑ Q ∈ C, w Q*w Q at ceiling
  rw [← paired_disjoint_count M A H a aa (fun _ _ => inter_subset_right) bal,counted_missing G sat.prop M A,squares] at ceiling
  have cases := seven_residual_types_89 G sat order cap mass seven types bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  rcases cases with ⟨empty,_,twelve,edges⟩|⟨one,_,ten⟩
  · change (∑ x ∈ M, (mask G M x).card) = 52 at edges
    rw [if_pos empty] at big ⊢
    rw [show q=6 by omega,big,edges] at ceiling
    dsimp only [H]; omega
  · obtain ⟨u,ku⟩ := card_eq_one.mp one
    have hu : u ∈ K := by simp [ku]
    have ne : K ≠ ∅ := fun h => by rw [h,card_empty] at one; omega
    rw [if_neg ne] at big ⊢
    rw [show q=5 by omega,big] at ceiling
    obtain ⟨_,_,_,_,edges,_,_⟩ := seven_common_core_89 G sat order cap mass seven bad
    change (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 52 at edges
    simp only [ku,sum_singleton] at edges
    have na := mem_compl.mp (mem_sdiff.mp hu).1
    have nd : G.degree u ≠ 9 := fun g => na (mem_filter.mpr ⟨mem_univ _,g⟩)
    have := cap u; dsimp only [H]; omega

private abbrev CubeRow := Bool × Bool × Bool
private abbrev leftBit (r : CubeRow) := r.1
private abbrev midBit (r : CubeRow) := r.2.1
private abbrev rightBit (r : CubeRow) := r.2.2
private def fullPair (R : Finset CubeRow) (i j : CubeRow → Bool) : Prop :=
  ∀ b c : Bool, ∃ r ∈ R, i r = b ∧ j r = c

private abbrev avoids (i j : CubeRow → Bool) (b c : Bool) (r : CubeRow) : Prop :=
  ¬ (i r = b ∧ j r = c)

private theorem cube_rows (R : Finset CubeRow)
    (lm : ¬ fullPair R leftBit midBit) (lr : ¬ fullPair R leftBit rightBit) :
    R.card ≤ 5 ∧ (¬ fullPair R midBit rightBit → R.card ≤ 4) := by
  classical
  have excluded {i j} (h : ¬ fullPair R i j) : ∃ b c, ∀ r ∈ R, avoids i j b c r := by
    unfold fullPair at h; push Not at h
    obtain ⟨b,c,no⟩ := h
    exact ⟨b,c,fun r hr both => no r hr both.1 both.2⟩
  obtain ⟨b,c,bc⟩ := excluded lm
  obtain ⟨e,f,ef⟩ := excluded lr
  let allowed := univ.filter (fun r : CubeRow => avoids leftBit midBit b c r ∧ avoids leftBit rightBit e f r)
  have sub : R ⊆ allowed := fun r hr => mem_filter.mpr ⟨mem_univ _,bc r hr,ef r hr⟩
  constructor
  · apply (card_le_card sub).trans
    cases b <;> cases c <;> cases e <;> cases f <;> decide +kernel
  · intro mr; obtain ⟨u,v,uv⟩ := excluded mr
    have sub2 : R ⊆ allowed.filter (avoids midBit rightBit u v) := fun r hr => mem_filter.mpr ⟨sub hr,uv r hr⟩
    apply (card_le_card sub2).trans
    cases b <;> cases c <;> cases e <;> cases f <;> cases u <;> cases v <;> decide +kernel

omit [Fintype V] in
private theorem block_zero_of_rows (A P Q : Finset V) (code : V → CubeRow)
    (i j : CubeRow → Bool)
    (ci : ∀ x ∈ A, i (code x) = true ↔ x ∈ P) (cj : ∀ x ∈ A, j (code x) = true ↔ x ∈ Q)
    (full : fullPair (A.image code) i j) : block A P Q = 0 := by
  classical
  have hit (b c : Bool) : ∃ x ∈ A, i (code x) = b ∧ j (code x) = c := by
    obtain ⟨r,hr,ir,jr⟩ := full b c; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact ⟨x,hx,ir,jr⟩
  obtain ⟨x,hx,xp,xq⟩ := hit true true
  have pp : ¬ Disjoint P Q := fun d => disjoint_left.mp d ((ci x hx).mp xp) ((cj x hx).mp xq)
  obtain ⟨y,hy,yp,yq⟩ := hit true false
  have pn : ¬ Disjoint P (A \ Q) := fun d => disjoint_left.mp d ((ci y hy).mp yp)
    (mem_sdiff.mpr ⟨hy,fun h => Bool.noConfusion (yq.symm.trans ((cj y hy).mpr h))⟩)
  obtain ⟨z,hz,zp,zq⟩ := hit false true
  have np : ¬ Disjoint (A \ P) Q := fun d => disjoint_left.mp d
    (mem_sdiff.mpr ⟨hz,fun h => Bool.noConfusion (zp.symm.trans ((ci z hz).mpr h))⟩) ((cj z hz).mp zq)
  obtain ⟨v,hv,vp,vq⟩ := hit false false
  have nn : ¬ Disjoint (A \ P) (A \ Q) := fun d => disjoint_left.mp d
    (mem_sdiff.mpr ⟨hv,fun h => Bool.noConfusion (vp.symm.trans ((ci v hv).mpr h))⟩)
    (mem_sdiff.mpr ⟨hv,fun h => Bool.noConfusion (vq.symm.trans ((cj v hv).mpr h))⟩)
  simp [block,sepBit,pp,pn,np,nn]

omit [Fintype V] in
private theorem block_symm (A P Q : Finset V) : block A P Q = block A Q P := by
  have s (I J : Finset V) : sepBit I J = sepBit J I := by
    by_cases h : Disjoint I J
    · simp [sepBit,h,h.symm]
    · have k : ¬ Disjoint J I := fun d => h d.symm
      simp [sepBit,h,k]
  unfold block; rw [s P Q,s P (A \ Q),s (A \ P) Q,s (A \ P) (A \ Q)]; omega

omit [Fintype V] in
private theorem triple_row_bound (A : Finset V) (P Q T : Finset V) (S : Finset (Finset V))
    (e : S = {P,Q,T}) :
    let code (x : V) : CubeRow := (decide (x ∈ P),decide (x ∈ Q),decide (x ∈ T))
    ((A.image (fun x => S.filter (fun U => x ∈ U))).card ≤ (A.image code).card) := by
  classical
  intro code
  let read (r : CubeRow) : Finset (Finset V) := (if leftBit r then {P} else ∅) ∪ (if midBit r then {Q} else ∅) ∪
    (if rightBit r then {T} else ∅)
  have sub : A.image (fun x => S.filter (fun U => x ∈ U)) ⊆ (A.image code).image read := by
    intro R hR; obtain ⟨x,hx,rfl⟩ := mem_image.mp hR
    apply mem_image.mpr; refine ⟨code x,mem_image_of_mem _ hx,?_⟩
    ext U; simp only [e,read,code,leftBit,midBit,rightBit,decide_eq_true_eq,mem_union,mem_filter,
      mem_insert,mem_singleton]
    by_cases xp : x ∈ P <;> by_cases xq : x ∈ Q <;> by_cases xt : x ∈ T <;>
      simp [xp,xq,xt] <;> grind
  exact (card_le_card sub).trans card_image_le

omit [Fintype V] in
private theorem row_defect_and_five (A : Finset V) (C : Finset (Finset V)) (a : V)
    (w : Finset V → ℕ) (P : Finset V) (b d : ℕ)
    (cols : ∀ X ∈ C, a ∈ X ∧ X ⊆ A ∧ X ≠ A)
    (three : C.card = 3) (hp : P ∈ C) (big : w P = b)
    (rest : ∀ X ∈ C.erase P, w X = 1)
    (edge : (if b = 4 then 52 else 36) + d ≤ ∑ X ∈ C, ∑ Y ∈ C, w X*w Y*block A X Y)
    (profile : b = 4 ∨ b = 3) :
    ((A.image (fun x => C.filter (fun X => x ∈ X))).card + d ≤ if b = 4 then 6 else 4) ∧
    (A.image (fun x => C.filter (fun X => x ∈ X))).card ≤ 5 := by
  classical
  have rem : (C.erase P).card = 2 := by rw [card_erase_of_mem hp,three]
  obtain ⟨Q,T,qt,e⟩ := card_eq_two.mp rem
  have hq : Q ∈ C.erase P := by simp [e]
  have ht : T ∈ C.erase P := by simp [e]
  have pq := (mem_erase.mp hq).1.symm
  have pt := (mem_erase.mp ht).1.symm
  have qC := (mem_erase.mp hq).2
  have tC := (mem_erase.mp ht).2
  have eqC : C = {P,Q,T} := by rw [← e,insert_erase hp]
  let code (x : V) : CubeRow := (decide (x ∈ P),decide (x ∈ Q),decide (x ∈ T))
  let R := A.image code
  have num := triple_row_bound A P Q T C eqC
  change _ ≤ R.card at num
  have pq0 (f : fullPair R leftBit midBit) : block A P Q = 0 :=
    block_zero_of_rows A P Q code leftBit midBit (by simp [code,leftBit]) (by simp [code,midBit]) f
  have pt0 (f : fullPair R leftBit rightBit) : block A P T = 0 :=
    block_zero_of_rows A P T code leftBit rightBit (by simp [code,leftBit]) (by simp [code,rightBit]) f
  have qt0 (f : fullPair R midBit rightBit) : block A Q T = 0 :=
    block_zero_of_rows A Q T code midBit rightBit (by simp [code,midBit]) (by simp [code,rightBit]) f
  have lim {X Y} (cx : X ∈ C) (cy : Y ∈ C) := block_small A X Y (cols X cx).1 (cols Y cy).1
    (cols X cx).2.1 (cols Y cy).2.1 (cols X cx).2.2 (cols Y cy).2.2
  have l1 := lim hp hp; have l2 := lim qC qC; have l3 := lim tC tC
  have l4 := lim hp qC; have l5 := lim hp tC; have l6 := lim qC tC
  simp at l1 l2 l3
  simp only [if_neg pq] at l4
  simp only [if_neg pt] at l5
  simp only [if_neg qt] at l6
  have fresh : P ∉ ({Q,T} : Finset (Finset V)) := by simp [pq,pt]
  simp only [eqC,sum_insert fresh,sum_pair qt,big,rest Q hq,rest T ht,one_mul,mul_one,
    block_symm A Q P,block_symm A T P,block_symm A T Q] at edge
  rcases profile with rfl|rfl
  all_goals
    norm_num only [if_true,if_false,reduceCtorEq] at edge ⊢
    have no1 : ¬ fullPair R leftBit midBit := by intro f; have := pq0 f; omega
    have no2 : ¬ fullPair R leftBit rightBit := by intro f; have := pt0 f; omega
    obtain ⟨five,four⟩ := cube_rows R no1 no2
    by_cases last : fullPair R midBit rightBit
    · have := qt0 last; constructor <;> omega
    · have := four last; constructor <;> omega

omit [Fintype V] in
private theorem row_defect_trade (A : Finset V) (C : Finset (Finset V)) (a : V)
    (w : Finset V → ℕ) (P : Finset V) (b d : ℕ)
    (cols : ∀ X ∈ C, a ∈ X ∧ X ⊆ A ∧ X ≠ A)
    (three : C.card = 3) (hp : P ∈ C) (big : w P = b)
    (rest : ∀ X ∈ C.erase P, w X = 1)
    (edge : (if b = 4 then 52 else 36) + d ≤ ∑ X ∈ C, ∑ Y ∈ C, w X*w Y*block A X Y)
    (profile : b = 4 ∨ b = 3) :
    (A.image (fun x => C.filter (fun X => x ∈ X))).card + d ≤ if b = 4 then 6 else 4 :=
  (row_defect_and_five A C a w P b d cols three hp big rest edge profile).1

private theorem heavy_fiber_bound (ht : G.CliqueFree 3) (A K M : Finset V) (P : Finset V)
    (nonP : P.Nonempty)
    (outside : ∀ x ∈ M, G.neighborFinset x ⊆ A ∪ K ∪ M)
    (k1 : K.card ≤ 1)
    (small : M.card ≤ (M.filter (fun x => mask G A x = P)).card +
      (M.filter (fun x => mask G A x = A \ P)).card + 4)
    (exactK : K.Nonempty → (∑ x ∈ M, (M.filter (fun y =>
      Disjoint (mask G A x) (mask G A y) ∧ ¬ G.Adj x y)).card) = 0) :
    let H := mask G A
    let D := ∑ x ∈ M, (M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card
    (M.image (fun x => G.neighborFinset x)).card ≤ 6 + K.card + D := by
  classical
  intro H D
  let miss (x : V) := M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)
  let B := M.filter fun x => 0 < (miss x).card
  have cardB : B.card ≤ D := by
    change (M.filter (fun x => 0 < (miss x).card)).card ≤ ∑ x ∈ M, (miss x).card
    rw [← Nat.cast_id ((M.filter (fun x => 0 < (miss x).card)).card),← sum_boole]
    apply sum_le_sum; intro x _; split <;> omega
  let X := M.filter (fun x => H x = P)
  let Y := M.filter (fun x => H x = A \ P)
  let tailSet := M \ (X ∪ Y)
  have sep : Disjoint X Y := by
    apply Finset.disjoint_left.mpr; intro x xx yy; obtain ⟨v,vp⟩ := nonP
    have e := (mem_filter.mp xx).2.symm.trans (mem_filter.mp yy).2
    exact (mem_sdiff.mp (e ▸ vp)).2 vp
  have sizeT : tailSet.card ≤ 4 := by
    change M.card ≤ X.card + Y.card + 4 at small
    dsimp only [tailSet]; rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)),card_union_of_disjoint sep]
    omega
  let build (I J : Finset V) := I ∪ J ∪ M.filter (fun y => Disjoint I (H y))
  have ident {x : V} (hx : x ∈ M) (ok : x ∉ B) : G.neighborFinset x = build (H x) (mask G K x) := by
    ext y; simp only [build,mem_union,mem_filter]; constructor
    · intro ny; rcases mem_union.mp (outside x hx ny) with ak|my
      · rcases mem_union.mp ak with ay|ky
        · exact Or.inl (Or.inl (mem_inter.mpr ⟨ny,ay⟩))
        · exact Or.inl (Or.inr (mem_inter.mpr ⟨ny,ky⟩))
      · exact Or.inr ⟨my,mask_disjoint G ht A ((G.mem_neighborFinset _ _).mp ny)⟩
    · rintro ((hy|hy)|⟨my,ds⟩)
      · exact (mem_inter.mp hy).1
      · exact (mem_inter.mp hy).1
      · by_contra no
        exact ok (mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨my,ds,fun adj => no ((G.mem_neighborFinset _ _).mpr adj)⟩⟩⟩)
  have heavy {x} (hx : x ∈ M) (out : x ∉ tailSet) : H x = P ∨ H x = A \ P := by
    by_contra! no
    exact out (mem_sdiff.mpr ⟨hx,fun h => (mem_union.mp h).elim
      (fun xx => no.1 (mem_filter.mp xx).2) (fun yy => no.2 (mem_filter.mp yy).2)⟩)
  let baseSet : Finset (Finset V) := {build P ∅,build (A \ P) ∅}
  have core {x} (hxy : H x = P ∨ H x = A \ P) : build (H x) ∅ ∈ baseSet := by
    rcases hxy with h|h <;> simp [baseSet,h]
  have options : ∃ pool : Finset (Finset V), pool.card ≤ 2+K.card ∧
      ∀ x ∈ M, x ∉ tailSet → x ∉ B → G.neighborFinset x ∈ pool := by
    by_cases empty : K = ∅
    · refine ⟨baseSet,?_,?_⟩
      · simp only [empty,card_empty,add_zero]; exact card_le_two
      · intro x hx out ok; rw [ident hx ok]; simpa only [mask,empty,inter_empty] using core (heavy hx out)
    · have uk := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      have one : K.card = 1 := by omega
      obtain ⟨u,ku⟩ := card_eq_one.mp one
      have d0 : D = 0 := exactK (nonempty_iff_ne_empty.mpr empty)
      have noB : B = ∅ := card_eq_zero.mp (by omega)
      have uniform : ∃ I, ∀ x ∈ M, x ∉ tailSet → G.Adj x u → H x = I := by
        by_cases witness : ∃ x ∈ M, H x = P ∧ G.Adj x u
        · obtain ⟨x,hx,xp,xu⟩ := witness
          refine ⟨P,?_⟩; intro y hy out yu
          rcases heavy hy out with yp|yn; · exact yp
          exfalso
          have ds : Disjoint (H x) (H y) := by rw [xp,yn]; exact Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)
          have no : ¬ G.Adj x y := neighbor_independent G ht u x y
            ((G.mem_neighborFinset _ _).mpr xu.symm) ((G.mem_neighborFinset _ _).mpr yu.symm)
          have bx : x ∈ B := mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ds,no⟩⟩⟩
          simp [noB] at bx
        · refine ⟨A \ P,?_⟩; intro x hx out xu
          exact (heavy hx out).resolve_left (fun xp => witness ⟨x,hx,xp,xu⟩)
      obtain ⟨I,ui⟩ := uniform
      refine ⟨insert (build I K) baseSet,?_,?_⟩
      · have l := card_insert_le (build I K) baseSet
        have h : baseSet.card ≤ 2 := card_le_two
        omega
      · intro x hx out ok; rw [ident hx ok]
        by_cases xu : G.Adj x u
        · have mk : mask G K x = K := by ext z; simp [mask,ku]; grind
          rw [mk,ui x hx out xu]; exact mem_insert_self _ _
        · have mk : mask G K x = ∅ := by ext z; simp [mask,ku]; grind
          rw [mk]; exact mem_insert_of_mem (core (heavy hx out))
  obtain ⟨pool,limit,rep⟩ := options
  let N := fun x => G.neighborFinset x
  have incl : M.image N ⊆ tailSet.image N ∪ B.image N ∪ pool := by
    intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    by_cases tailx : x ∈ tailSet; · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ tailx))
    by_cases bx : x ∈ B; · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ bx))
    exact mem_union_right _ (rep x hx tailx bx)
  have r := card_le_card incl
  have t := card_union_le (tailSet.image N) (B.image N)
  have s := card_union_le (tailSet.image N ∪ B.image N) pool
  have t' : (tailSet.image N).card ≤ tailSet.card := card_image_le
  have s' : (B.image N).card ≤ B.card := card_image_le
  change (M.image N).card ≤ _; omega

/-- With fourteen or more distinct open neighborhoods, a maximal triangle-free
graph of maximum degree nine on twenty-two vertices and 89 edges admits the
seventeen-deletion cut even when exactly seven vertices have degree nine. -/
theorem seven_nines_89 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 89)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  let H := mask G A
  let N := fun x => G.neighborFinset x
  let D := ∑ x ∈ M, (M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card
  change A.card = 7 at seven
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (by omega)
  let C := M.image (fun x => orient A a (H x))
  let w (P : Finset V) := (M.filter (fun x => H x = P)).card
  obtain ⟨three,P,hp,big,rest⟩ := seven_three_columns_89 G sat order cap mass seven types bad a aa
  change C.card = 3 at three
  change w P = (if K = ∅ then 4 else 3) at big
  change ∀ Q ∈ C.erase P, w Q = 1 at rest
  obtain ⟨nh,prop⟩ := middle_mask_properties G A
  have cols := orient_properties M A H a aa (fun _ _ => inter_subset_right) nh prop
  have bal := seven_complementary_89 G sat order cap mass seven types bad
  have comp := bal P (cols P hp).2.1
  change w P = (M.filter (fun x => H x = A \ P)).card at comp
  have cases := seven_residual_types_89 G sat order cap mass seven types bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  obtain ⟨k1,_,_,twins,edges,_,_⟩ := seven_common_core_89 G sat order cap mass seven bad
  change K.card ≤ 1 at k1
  change ∀ f ∈ F, N f = A ∪ K at twins
  change (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 52 at edges
  have parts (x) : x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M := by
    by_cases ha : x ∈ A; · exact Or.inl ha
    by_cases hf : x ∈ F; · exact Or.inr (Or.inl hf)
    by_cases hk : x ∈ K; · exact Or.inr (Or.inr (Or.inl hk))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr ha,by simpa [mem_union] using And.intro hf hk⟩)))
  have outside (x) (hx : x ∈ M) : N x ⊆ A ∪ K ∪ M := by
    intro y ny; rcases parts y with ay|fy|ky|my
    · exact mem_union_left _ (mem_union_left _ ay)
    · have nx : x ∈ N y := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ny).symm
      rw [twins y fy] at nx; rcases mem_union.mp nx with ax|kx
      · exact (mem_compl.mp (mem_sdiff.mp hx).1 ax).elim
      · exact ((mem_sdiff.mp hx).2 (mem_union_right _ kx)).elim
    · exact mem_union_left _ (mem_union_right _ ky)
    · exact mem_union_right _ my
  have small : M.card ≤ w P + (M.filter (fun x => H x = A \ P)).card + 4 := by
    rw [← comp,big]; rcases cases with ⟨ek,_,sz,_⟩|⟨one,_,sz⟩
    · simp [ek,sz]
    · have ne : K ≠ ∅ := fun h => by rw [h,card_empty] at one; omega
      simp [ne,sz]
  have debt := seven_missing_edges_89 G sat order cap mass seven types bad
  change D ≤ if K = ∅ then 2 else 0 at debt
  have exactK (k : K.Nonempty) : D = 0 := by rw [if_neg k.ne_empty] at debt; omega
  have mt := heavy_fiber_bound G sat.prop A K M P ⟨a,(cols P hp).1⟩ outside k1 small exactK
  change (M.image N).card ≤ 6 + K.card + D at mt
  have ind : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have full (x) (hx : x ∈ A) (f) (hf : f ∈ F) : G.Adj x f :=
    (G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 x hx)
  have void (x) (hx : x ∈ A) (k) (hk : k ∈ K) (adj : G.Adj x k) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset _ _).mpr adj⟩)
  have hr := high_row_count G A F K M a parts ind full void
  let R := A.image (fun x => C.filter (fun X => x ∈ X))
  change (A.image N).card ≤ R.card at hr
  have iden := paired_disjoint_count M A H a aa (fun _ _ => inter_subset_right) bal
  rw [counted_missing G sat.prop M A] at iden
  change (∑ x ∈ M, (mask G M x).card) + D = ∑ X ∈ C, ∑ Y ∈ C, w X*w Y*block A X Y at iden
  have floor : (if w P = 4 then 52 else 36) + D ≤ ∑ X ∈ C, ∑ Y ∈ C, w X*w Y*block A X Y := by
    rw [← iden]; apply Nat.add_le_add_right
    by_cases ek : K = ∅
    · rw [if_pos ek] at big; rw [big,if_pos rfl]; simpa [ek] using edges.ge
    · rw [if_neg ek] at big; rw [big,if_neg (by decide : (3:ℕ) ≠ 4)]
      have low (x) (hk : x ∈ K) : G.degree x ≤ 8 := by
        have na := mem_compl.mp (mem_sdiff.mp hk).1
        have ne : G.degree x ≠ 9 := fun g => na (mem_filter.mpr ⟨mem_univ _,g⟩)
        have := cap x; omega
      have l := sum_le_sum low; rw [sum_const,Nat.nsmul_eq_mul] at l; omega
  have wp : w P = 4 ∨ w P = 3 := by rw [big]; split <;> simp
  have trade := row_defect_trade A C a w P (w P) D cols three hp rfl rest floor wp
  change R.card + D ≤ if w P = 4 then 6 else 4 at trade
  have ft : (F.image N).card ≤ 1 := by
    have ss : F.image N ⊆ {A ∪ K} := by
      intro T h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h; exact mem_singleton.mpr (twins f hf)
    simpa only [card_singleton] using card_le_card ss
  have kt : (K.image N).card ≤ K.card := card_image_le
  have joined : univ.image N ⊆ A.image N ∪ F.image N ∪ K.image N ∪ M.image N := by
    intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases parts x with h|h|h|h <;> simp only [mem_union]
    · exact Or.inl (Or.inl (Or.inl (mem_image_of_mem _ h)))
    · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ h)))
    · exact Or.inl (Or.inr (mem_image_of_mem _ h))
    · exact Or.inr (mem_image_of_mem _ h)
  have v := card_le_card joined
  have v1 := card_union_le (A.image N) (F.image N)
  have v2 := card_union_le (A.image N ∪ F.image N) (K.image N)
  have v3 := card_union_le (A.image N ∪ F.image N ∪ K.image N) (M.image N)
  change 14 ≤ (univ.image N).card at types
  by_cases ek : K = ∅
  · have kk : K.card = 0 := by simp [ek]
    simp only [if_pos ek] at big
    rw [if_pos big] at trade; omega
  · simp only [if_neg ek] at big
    simp only [big,if_neg (by decide : (3:ℕ) ≠ 4)] at trade; omega

/-- The full 89-edge layer with at least fourteen open-neighborhood types.
Only the ambient graph is required to have this many types. -/
theorem degree_nine_types_from_89 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : 89 ≤ G.edgeFinset.card)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases many : 90 ≤ G.edgeFinset.card
  · exact degree_nine_from_90 G ht order cap many
  have e : G.edgeFinset.card = 89 := by omega
  by_cases seven : (univ.filter (fun x => G.degree x = 9)).card = 7
  · by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
    · exact seven_nines_89 G sat order cap e seven types
    · exact nonsaturated_step_from_87 G ht order cap (by omega) sat (fun H hh hcap inc => degree_nine_from_90 H hh order hcap (by omega))
  · exact degree_nine_89_except_seven G ht order cap e seven


private theorem five_edges_outside (ht : G.CliqueFree 3) (S : Finset V) (nine : S.card = 9)
    (ind : Independent G S) (mass : G.edgeFinset.card = 88) :
    let n (x : V) := (mask G S x).card
    let X := Sᶜ.filter (fun x => n x = 5)
    let δ (x : V) := 8 - G.degree x
    let w := ∑ x ∈ S, G.degree x
    3*X.card + w ≤ 88 + ∑ x ∈ Sᶜ, δ x := by
  classical
  intro n X δ w
  have adjBound {x y} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have u : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have l := card_le_card u; rwa [card_union_of_disjoint (mask_disjoint G ht S xy),nine] at l
  have inc := internal_sum G Sᶜ S
  have row (x) (sx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x ∈ Sᶜ, n x) = w at inc
  have iX : Independent G X := by
    intro x hx y hy xy
    have l := adjBound xy; have a1 := (mem_filter.mp hx).2; have a2 := (mem_filter.mp hy).2
    change n x = 5 at a1; change n y = 5 at a2; omega
  -- No edge induced outside S can meet X twice.
  let R := Sᶜ \ X
  have cover {x} (hx : x ∈ X) : G.neighborFinset x ⊆ S ∪ R := by
    intro y ny; by_cases sy : y ∈ S; · exact mem_union_left _ sy
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr sy,fun yy => iX x hx y yy ((G.mem_neighborFinset _ _).mp ny)⟩)
  have partition : Disjoint S R := Finset.disjoint_left.mpr fun _ h r => (mem_compl.mp (mem_sdiff.mp r).1) h
  have extdeg (x) (hx : x ∈ X) : n x + (mask G R x).card = G.degree x := by
    rw [show n x = (mask G S x).card from rfl,← mask_add G x S R partition]
    simp [mask,inter_eq_left.mpr (cover hx)]
  have gain (x) (hx : x ∈ X) : 3 ≤ (mask G R x).card + δ x := by
    have d := extdeg x hx; have nx := (mem_filter.mp hx).2
    change n x = 5 at nx
    have v : 8 ≤ G.degree x + δ x := by dsimp [δ]; omega
    omega
  have l := sum_le_sum gain
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at l
  have xsub : X ⊆ Sᶜ := filter_subset _ _
  have dx := sum_le_sum_of_subset_of_nonneg xsub (f := δ) (fun _ _ _ => Nat.zero_le _)
  have xi := internal_sum G X R
  have xr : Disjoint X R := Finset.disjoint_left.mpr fun _ h r => (mem_sdiff.mp r).2 h
  have split : X ∪ R = Sᶜ := union_sdiff_of_subset xsub
  have more (r) (_ : r ∈ R) : (mask G X r).card ≤ (mask G Sᶜ r).card :=
    card_le_card (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,xsub (mem_inter.mp h).2⟩)
  have b := sum_le_sum more
  have h (x) (hx : x ∈ X) : (mask G Sᶜ x).card = (mask G R x).card := by
    apply congrArg Finset.card; ext y; constructor
    · intro m; rcases mem_union.mp (cover hx (mem_inter.mp m).1) with sy|ry
      · exact ((mem_compl.mp (mem_inter.mp m).2) sy).elim
      · exact mem_inter.mpr ⟨(mem_inter.mp m).1,ry⟩
    · intro m; exact mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩
  have sumOut := sum_union xr (f := fun x => (mask G Sᶜ x).card)
  rw [split,sum_congr rfl h] at sumOut
  have allOut (x) (_ : x ∈ Sᶜ) : (mask G Sᶜ x).card + n x = G.degree x := by
    have z := card_sdiff_add_card_inter (G.neighborFinset x) S
    simpa only [n,mask,sdiff_eq_inter_compl,G.card_neighborFinset_eq_degree] using z
  have d := sum_congr rfl allOut
  rw [sum_add_distrib,inc] at d
  have grand := sum_add_sum_compl S (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at grand
  change w + _ = _ at grand
  omega

/-- At 88 edges a failing graph has at most seven degree-nine vertices. Its
total deficit below eight equals their number, and each of their neighborhoods
contains at least two units of that deficit. -/
theorem frontier_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let δ (x : V) := 8 - G.degree x
    A.card ≤ 7 ∧ (∑ x, δ x) = A.card ∧
      (∀ a ∈ A, 2 ≤ ∑ x ∈ G.neighborFinset a, δ x) ∧
      ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9 := by
  classical
  intro A δ
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have cut (I : Finset V) (hi : Independent G I) : (∑ x ∈ I, G.degree x) ≤ 70 := by
    have eq := independent_identity G I hi
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ I)) := by by_contra! h; exact bad ⟨_,h⟩
    omega
  have a7 := cut A ia
  rw [sum_congr rfl da,sum_const,Nat.nsmul_eq_mul] at a7
  have ds := deficit_identity G order cap
  change (∑ x ∈ Aᶜ, δ x) + 2*G.edgeFinset.card = 176+A.card at ds
  have both := sum_add_sum_compl A δ
  have za : (∑ x ∈ A, δ x) = 0 := sum_eq_zero fun x hx => by simp [δ,da x hx]
  rw [za,zero_add] at both
  have tot : (∑ x, δ x) = A.card := by omega
  have bound (I : Finset V) : 8*I.card ≤ (∑ x ∈ I, G.degree x) + ∑ x ∈ I, δ x := by
    have l := sum_le_sum (s := I) (fun (x : V) _ => show 8 ≤ G.degree x + δ x by dsimp [δ]; omega)
    simpa only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,Nat.mul_comm 8] using l
  refine ⟨by omega,tot,?_,?_⟩
  · intro a ha
    have l := bound (G.neighborFinset a)
    have u := cut _ (fun x hx y hy => neighbor_independent G ht a x y hx hy)
    rw [G.card_neighborFinset_eq_degree,da a ha] at l; omega
  · intro I hi; have s := cut I hi; have v := bound I
    have k := sum_le_univ_sum_of_nonneg (s := I) (f := δ) (fun _ => Nat.zero_le _); omega

/-- With at most three degree-nine vertices, each high vertex in a saturated
88-edge failure must have at least three twins counting itself. Every other
vertex outside its neighborhood attaches to it four or five times. -/
theorem few_high_root_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    A.card ≤ 3 → ∀ a ∈ A,
      let S := G.neighborFinset a
      let C := A.filter (fun x => G.neighborFinset x = S)
      3 ≤ C.card ∧ ∀ x ∈ Sᶜ, G.neighborFinset x ≠ S →
        (mask G S x).card = 4 ∨ (mask G S x).card = 5 := by
  classical
  intro A few a ha S C
  let δ (x : V) := 8 - G.degree x
  let n (x : V) := (mask G S x).card
  let w := ∑ x ∈ S, G.degree x
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have sl (x) (sx : x ∈ S) : G.degree x ≤ 8 := by
    have nd : G.degree x ≠ 9 := fun h => ia a ha x ((da x).mpr h) ((G.mem_neighborFinset _ _).mp sx)
    have := cap x; omega
  obtain ⟨_,total,inside,_⟩ := frontier_88 G sat.prop order cap mass bad
  change (∑ x, δ x) = A.card at total
  have two := inside a ha
  change 2 ≤ ∑ x ∈ S, δ x at two
  have rem := sum_add_sum_compl S δ
  rw [total] at rem
  have budget := sum_congr (s₁ := S) rfl (fun x hx => Nat.sub_add_cancel (sl x hx))
  change (∑ x ∈ S, (δ x + G.degree x)) = ∑ _ ∈ S, 8 at budget
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at budget
  change (∑ x ∈ S, δ x) + w = _ at budget
  have score : 69 ≤ w ∧ w ≤ 70 := by omega
  have lower (x) (ox : x ∈ Sᶜ) : 4 ≤ n x := by
    have d := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) ox
    have comp : 8 ≤ G.degree x + δ x := by dsimp [δ]; omega
    have e := transfer G S {x} (disjoint_singleton_right.mpr (mem_compl.mp ox)) ind
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    have fail : 34 < lossOn G univ (fun y => decide (y ∈ S ∪ {x})) := by by_contra! h; exact bad ⟨_,h⟩
    simp only [sum_singleton,mass] at e
    change _ + 2*(w + G.degree x) = 2*88 + 4*n x at e; omega
  have adjBound {x y} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have u : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have l := card_le_card u; rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at l
  have profile (x) (ox : x ∈ Sᶜ) (ne : G.neighborFinset x ≠ S) : n x = 4 ∨ n x = 5 := by
    have notSub : ¬ G.neighborFinset x ⊆ S := fun sub => ne (equal_of_neighbor_subset G sat sub)
    obtain ⟨y,yx,ys⟩ := not_subset.mp notSub
    have l := lower y (mem_compl.mpr ys)
    have u := adjBound ((G.mem_neighborFinset _ _).mp yx)
    have := lower x ox; omega
  refine ⟨?_,profile⟩
  let X := Sᶜ.filter (fun x => n x = 5)
  have inc := internal_sum G Sᶜ S
  have row (x) (sx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x ∈ Sᶜ, n x) = w at inc
  have tally (x) (ox : x ∈ Sᶜ) : n x = 4 + (if n x = 5 then 1 else 0) +
      (if G.neighborFinset x = S then 5 else 0) := by
    by_cases same : G.neighborFinset x = S
    · have nx : n x = 9 := by simp [n,mask,same,nine]
      simp [nx,same]
    · rcases profile x ox same with e|e <;> simp [e,same]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    co,mul_zero,add_zero] at count
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x = S) = C := high_twins_eq G ia da ha
  rw [eqC] at count
  change w = 13*4 + X.card + C.card*5 at count
  have ext := five_edges_outside G sat.prop S nine ind mass
  change 3*X.card + w ≤ 88 + ∑ x ∈ Sᶜ, δ x at ext
  omega


/-- A triple of twins of degree four in a ten-vertex triangle-free graph uses
twelve edges to its common neighborhood. If one of those four common neighbors
sees only the triple, at most five edges can remain. All degrees here are
measured in the induced graph on T. -/
private theorem ten_twin_ceiling (ht : G.CliqueFree 3) (T : Finset V) (ten : T.card = 10)
    (cap : ∀ y ∈ T, (mask G T y).card ≤ 4) (x : V) (hx : x ∈ T)
    (three : (mask G T x).card = 3) (B : Finset V) (four : B.card = 4)
    (twins : ∀ f ∈ mask G T x, mask G T f = B) : (∑ v ∈ T, (mask G T v).card) ≤ 34 := by
  classical
  let F := mask G T x
  let U := T \ (F ∪ B)
  have ft : F ⊆ T := inter_subset_right
  obtain ⟨f,ff⟩ : F.Nonempty := card_pos.mp (by change F.card = 3 at three; omega)
  have bt : B ⊆ T := by rw [← twins f ff]; exact inter_subset_right
  have ut : U ⊆ T := sdiff_subset
  have flip {i j : V} {S : Finset V} (m : j ∈ mask G S i) (it : i ∈ T) : i ∈ mask G T j :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,it⟩
  have xb : x ∈ B := by rw [← twins f ff]; exact flip ff hx
  have fb : Disjoint F B := by
    apply Finset.disjoint_left.mpr; intro y yf yb
    rw [← twins f ff] at yb
    exact neighbor_independent G ht x f y (mem_inter.mp ff).1 (mem_inter.mp yf).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp yb).1)
  have du : Disjoint (F ∪ B) U := Finset.disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have whole : (F ∪ B) ∪ U = T := union_sdiff_of_subset (union_subset ft bt)
  have u3 : U.card = 3 := by
    change F.card = 3 at three
    dsimp only [U]; rw [card_sdiff_of_subset (union_subset ft bt),card_union_of_disjoint fb,ten,three,four]
  have maskB (b) (hb : b ∈ B) : mask G F b = F := by
    apply inter_eq_right.mpr; intro v vf
    have byv : b ∈ mask G T v := by rw [twins v vf]; exact hb
    exact (mem_inter.mp (flip byv (ft vf))).1
  have sumB : (∑ b ∈ B, (mask G T b).card) ≤ 15 := by
    have u := sum_le_sum (s := B.erase x) (fun b hb => cap b (bt (mem_erase.mp hb).2))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xb,four] at u
    have s := sum_erase_add B (fun b => (mask G T b).card) xb; omega
  have decomp (v : V) : (mask G T v).card =
      (mask G F v).card + (mask G B v).card + (mask G U v).card := by
    conv_lhs => rw [← whole]; rw [mask_add G v _ _ du,mask_add G v _ _ fb]
  have bu : (∑ b ∈ B, (mask G U b).card) ≤ 3 := by
    have l := sum_le_sum (s := B) (fun b hb => show 3 + (mask G U b).card ≤ (mask G T b).card by
      have h := decomp b; rw [maskB b hb,show F.card = 3 from three] at h; omega)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,four] at l; omega
  have zero (u) (hu : u ∈ U) : mask G F u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro v vu
    have vf := (mem_inter.mp vu).2; have uv := flip vu (ut hu); rw [twins v vf] at uv
    exact (mem_sdiff.mp hu).2 (mem_union_right _ uv)
  have sumU := sum_congr (s₁ := U) rfl (fun v hv => show (mask G T v).card = (mask G B v).card + (mask G U v).card by
    rw [decomp v,zero v hv,card_empty,zero_add])
  rw [sum_add_distrib,internal_sum G U B] at sumU
  have ui := three_internal G ht U u3
  have sumF := sum_congr (s₁ := F) rfl (fun f hf => (congrArg Finset.card (twins f hf)).trans four)
  rw [sum_const,Nat.nsmul_eq_mul,show F.card = 3 from three] at sumF
  have s := sum_union du (f := fun v => (mask G T v).card)
  rw [whole,sum_union fb] at s; omega


private theorem few_high_saturated_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (pos : 0 < (univ.filter (fun x => G.degree x = 9)).card)
    (few : (univ.filter (fun x => G.degree x = 9)).card ≤ 3) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  change 0 < A.card at pos; change A.card ≤ 3 at few
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  obtain ⟨a,ha⟩ := card_pos.mp pos
  let S := G.neighborFinset a
  let T := Sᶜ \ A
  let H := mask G S
  let R := mask G T
  let δ (x : V) := 8 - G.degree x
  obtain ⟨c3,profile⟩ := few_high_root_88 G sat order cap mass bad few a ha
  change 3 ≤ (A.filter (fun x => G.neighborFinset x = S)).card at c3
  have three : A.card = 3 := by have l := card_le_card (filter_subset (fun x => G.neighborFinset x = S) A); omega
  have all := eq_of_subset_of_card_le (filter_subset (fun x => G.neighborFinset x = S) A) (three.le.trans c3)
  have same {x} (ax : x ∈ A) : G.neighborFinset x = S := (mem_filter.mp (show x ∈ A.filter (fun y => G.neighborFinset y = S) from by rw [all]; exact ax)).2
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have sub : A ⊆ Sᶜ := fun x ax => mem_compl.mpr fun sx => ia a ha x ax ((G.mem_neighborFinset _ _).mp sx)
  have ten : T.card = 10 := by rw [show T.card = Sᶜ.card - A.card from card_sdiff_of_subset sub,card_compl,order,nine,three]
  have low {x} (na : x ∉ A) : G.degree x ≤ 8 := by have v := mt (da x).mpr na; have := cap x; omega
  have dt (x) (tx : x ∈ T) : G.degree x ≤ 8 := low (mem_sdiff.mp tx).2
  have pr (x) (tx : x ∈ T) : (H x).card = 4 ∨ (H x).card = 5 :=
    profile x (mem_sdiff.mp tx).1 (fun e => (mem_sdiff.mp tx).2 ((da x).mpr (by
      rw [← G.card_neighborFinset_eq_degree,e,nine])))
  have cover (x) (tx : x ∈ T) : G.neighborFinset x ⊆ S ∪ T := by
    intro y ny; by_cases sy : y ∈ S; · exact mem_union_left _ sy
    apply mem_union_right; apply mem_sdiff.mpr; refine ⟨mem_compl.mpr sy,?_⟩; intro ay
    have v := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ny).symm
    rw [same ay] at v; exact mem_compl.mp (mem_sdiff.mp tx).1 v
  have add (x) (tx : x ∈ T) : (H x).card + (R x).card = G.degree x := by
    have dis : Disjoint S T := Finset.disjoint_left.mpr fun _ h t => mem_compl.mp (mem_sdiff.mp t).1 h
    change (mask G S x).card + (mask G T x).card = _
    rw [← mask_add G x S T dis]; simp [mask,inter_eq_left.mpr (cover x tx)]
  have eqAdj {x y} (hx : x ∈ T) (hy : y ∈ T) : G.Adj x y ↔ Disjoint (H x) (H y) :=
    residual_disjoint_iff G sat S T nine (fun z tz => by change 4 ≤ (H z).card; rcases pr z tz with h|h <;> omega) cover hx hy
  have sameR {x y} (hx : x ∈ T) (hy : y ∈ T) (eq : H x = H y) : R x = R y := by
    ext v; by_cases tv : v ∈ T
    · simp only [R,mask,mem_inter,G.mem_neighborFinset,tv,and_true]; rw [eqAdj hx tv,eqAdj hy tv,eq]
    · simp [R,mask,tv]
  obtain ⟨_,total,inside,_⟩ := frontier_88 G sat.prop order cap mass bad
  change (∑ x, δ x) = A.card at total
  have ds := inside a ha
  change 2 ≤ ∑ x ∈ S, δ x at ds
  have ledger := sum_add_sum_compl S δ
  rw [total,three] at ledger
  have defT : (∑ x ∈ T, δ x) ≤ 1 := by
    have bound := sum_le_sum_of_subset_of_nonneg (show T ⊆ Sᶜ from sdiff_subset) (f := δ) (fun _ _ _ => Nat.zero_le _)
    omega
  -- Any subset of T with at least two vertices contains a regular low vertex.
  have regular (Z : Finset V) (zt : Z ⊆ T) (size : 2 ≤ Z.card) : ∃ v ∈ Z, G.degree v = 8 := by
    by_contra! no
    have d := sum_le_sum (s := Z) (fun z hz => show 1 ≤ δ z by
      have l := dt z (zt hz); have m := no z hz; dsimp [δ]; omega)
    have u := sum_le_sum_of_subset_of_nonneg zt (f := δ) (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at d; omega
  let w := ∑ x ∈ S, G.degree x
  have inc := internal_sum G Sᶜ S
  have row (x) (sx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  have h : (∑ x ∈ Sᶜ, (H x).card) = w := inc
  have fiveCount := sum_sdiff sub (f := fun x => (H x).card)
  have hw (x) (ax : x ∈ A) : (H x).card = 9 := by simp [H,mask,same ax,nine]
  rw [sum_congr rfl hw,sum_const,three,Nat.nsmul_eq_mul,h] at fiveCount
  change (∑ x ∈ T, (H x).card) + 3*9 = w at fiveCount
  have sl (x) (sx : x ∈ S) : G.degree x ≤ 8 := low (fun ax => (mem_compl.mp (sub ax)) sx)
  have sb := sum_congr (s₁ := S) rfl (fun x hx => Nat.sub_add_cancel (sl x hx))
  change (∑ x ∈ S, (δ x + G.degree x)) = ∑ _ ∈ S, 8 at sb
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at sb
  change (∑ x ∈ S, δ x) + w = _ at sb
  let X := T.filter (fun x => (H x).card = 5)
  have t := sum_congr (s₁ := T) rfl (fun x hx => show (H x).card = 4 + (if (H x).card = 5 then 1 else 0) by
    rcases pr x hx with e|e <;> simp [e])
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,ten,sum_boole,Nat.cast_id] at t
  change _ = 10*4 + X.card at t
  have enough (incident score inside outside fives : ℕ) (i : incident + 27 = score)
      (s : inside + score = 72) (d : inside + outside = 3) (t : incident = 40 + fives) :
      2 ≤ fives := by omega
  have x2 := enough _ _ _ _ X.card fiveCount sb ledger t
  obtain ⟨x,xx,dx⟩ := regular X (filter_subset _ _) x2
  obtain ⟨tx,nx⟩ := mem_filter.mp xx
  change (H x).card = 5 at nx
  have rx : (R x).card = 3 := by have k := add x tx; rw [nx,dx] at k; exact Nat.add_left_cancel (show 5 + (R x).card = 5 + 3 from k)
  have attach {v} (vx : v ∈ R x) : H v = S \ H x := by
    have vt := (mem_inter.mp vx).2
    have d := (eqAdj tx vt).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp vx).1)
    apply eq_of_subset_of_card_le (fun z zv => mem_sdiff.mpr ⟨(mem_inter.mp zv).2,fun zx => disjoint_left.mp d zx zv⟩)
    rw [card_sdiff_of_subset (show H x ⊆ S from inter_subset_right),nine,nx]
    change 4 ≤ (H v).card
    rcases pr v vt with e|e
    · exact e.ge
    · exact (show 4 ≤ 5 by decide).trans e.ge
  obtain ⟨f,fx,df⟩ := regular (R x) inter_subset_right (by rw [rx]; decide)
  have tf := (mem_inter.mp fx).2
  have nf : (H f).card = 4 := by rw [attach fx,card_sdiff_of_subset (show H x ⊆ S from inter_subset_right),nine,nx]
  have rf : (R f).card = 4 := by have j := add f tf; rw [nf,df] at j; exact Nat.add_left_cancel (show 4 + (R f).card = 4 + 4 from j)
  have rcap (v) (tv : v ∈ T) : (R v).card ≤ 4 := by
    have j := add v tv; have l := dt v tv; rcases pr v tv with z|z <;> rw [z] at j <;> exact (by clear * - j l; omega)
  have limit := ten_twin_ceiling G sat.prop T ten rcap x tx rx (R f) rf
    (fun v vx => sameR (mem_inter.mp vx).2 tf ((attach vx).trans (attach fx).symm))
  have ts := sum_congr (s₁ := T) rfl add
  rw [sum_add_distrib] at ts
  have split := sum_sdiff sub (f := fun v => G.degree v)
  rw [sum_congr rfl (fun v av => (da v).mp av),sum_const,three,Nat.nsmul_eq_mul] at split
  change (∑ v ∈ T, G.degree v) + 3*9 = ∑ v ∈ Sᶜ, G.degree v at split
  have grand := sum_add_sum_compl S (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at grand
  change w + _ = _ at grand
  change (∑ v ∈ T, (R v).card) ≤ 34 at limit
  have impossible (r i d o w deficit : ℕ) (bound : r ≤ 34) (t : i+r=d)
      (sc : d+27=o) (g : w+o=176) (sb : deficit+w=72)
      (ds : 2 ≤ deficit) (five : i+27=w) : False := by clear * - bound t sc g sb ds five; omega
  exact impossible _ _ _ _ _ _ limit ts split grand sb ds fiveCount


private theorem crowded_fives (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (cap : ∀ x, G.degree x ≤ 9) (S : Finset V) (nine : S.card = 9)
    (near : ∀ x ∈ Sᶜ, 4 ≤ (mask G S x).card)
    (deg : ∀ x ∈ Sᶜ, 8 ≤ G.degree x)
    (six : (Sᶜ.filter (fun x => (mask G S x).card = 5)).card = 6)
    (five : (Sᶜ.filter (fun x => (mask G S x).card = 4)).card = 5) : False := by
  classical
  let X := Sᶜ.filter (fun x => (mask G S x).card = 5)
  let Y := Sᶜ.filter (fun x => (mask G S x).card = 4)
  let R (x : V) := mask G Sᶜ x
  change X.card = 6 at six
  change Y.card = 5 at five
  have outsideCard (x) : (R x).card + (mask G S x).card = G.degree x := by
    simpa only [R,mask,sdiff_eq_inter_compl,G.card_neighborFinset_eq_degree] using
      card_sdiff_add_card_inter (G.neighborFinset x) S
  have lower {x} (xx : x ∈ X) : 3 ≤ (R x).card := by
    obtain ⟨ox,nx⟩ := mem_filter.mp xx
    have d := deg x ox; have h := outsideCard x; rw [nx] at h; omega
  have loc {x y} (xx : x ∈ X) (yx : y ∈ R x) : y ∈ Y ∧ mask G S x = S \ mask G S y := by
    have oy := (mem_inter.mp yx).2
    have dis := mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp (mem_inter.mp yx).1)
    have sub : mask G S x ⊆ S \ mask G S y := fun v h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).2,fun vy => disjoint_left.mp dis h vy⟩
    have c := card_le_card sub
    have e := card_sdiff_of_subset (show mask G S y ⊆ S from inter_subset_right)
    have nx := (mem_filter.mp xx).2
    have l := near y oy
    rw [e,nine,nx] at c
    refine ⟨mem_filter.mpr ⟨oy,by omega⟩,eq_of_subset_of_card_le sub ?_⟩; rw [e,nine,nx]; omega
  have identical {x z} (xx : x ∈ X) (zx : z ∈ X) : mask G S x = mask G S z := by
    have common : ¬ Disjoint (R x) (R z) := by
      intro dis
      have inside : R x ∪ R z ⊆ Y := union_subset (fun _ h => (loc xx h).1) (fun _ h => (loc zx h).1)
      have s := card_le_card inside; rw [card_union_of_disjoint dis,five] at s
      have l := lower xx; have k := lower zx; omega
    obtain ⟨v,vx,vz⟩ := Finset.not_disjoint_iff.mp common
    exact (loc xx vx).2.trans (loc zx vz).2.symm
  obtain ⟨x,xx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y,yx⟩ := card_pos.mp (show 0 < (R x).card by have := lower xx; omega)
  have oy := (mem_inter.mp yx).2
  have ny := (mem_filter.mp (loc xx yx).1).2
  have all {z} (oz : z ∈ Sᶜ) : G.Adj z y ↔ Disjoint (mask G S z) (mask G S y) :=
    residual_disjoint_iff G sat S Sᶜ nine near (fun _ _ => by simp) oz oy
  have dis := (all (mem_filter.mp xx).1).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp yx).1)
  have inc : X ⊆ R y := by
    intro z zx
    have adj := (all (mem_filter.mp zx).1).mpr (by rw [identical zx xx]; exact dis)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,(mem_filter.mp zx).1⟩
  have c := card_le_card inc; rw [six] at c
  have d := outsideCard y; rw [ny] at d; have := cap y; omega


/-- Transfer constraints at a high root with at most five high vertices. -/
private theorem root_switches_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    A.card ≤ 5 → ∀ a ∈ A,
      let S := G.neighborFinset a
      let n := fun x => (mask G S x).card
      let δ := fun x => 8 - G.degree x
      let D := ∑ x ∈ Sᶜ, δ x
      let w := ∑ x ∈ S, G.degree x
      let Z := Sᶜ.filter fun x => n x = 3
      w + A.card = D + 72 ∧ w ≤ 70 ∧
      (∀ x ∈ Sᶜ, 3 ≤ n x) ∧ Z.card ≤ 2 ∧
      (∀ x ∈ Z, D + 4 ≤ δ x + A.card) ∧ (Z.card = 2 → D + 8 ≤ 2*A.card) ∧
      (∀ L : Finset V, L ⊆ Sᶜ → Independent G L →
        w + (∑ x ∈ L, G.degree x) ≤ 70 + 2*∑ x ∈ L, n x) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → G.Adj x y) ∧
      ∀ x ∈ Sᶜ, G.neighborFinset x ≠ S → 6 ≤ n x →
        n x = 6 ∧ G.degree x = 7 ∧ Z.Nonempty := by
  classical
  intro A few a ha S n δ D w Z
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have sl (x) (sx : x ∈ S) : G.degree x ≤ 8 := by
    have nd : G.degree x ≠ 9 := fun h => ia a ha x ((da x).mpr h) ((G.mem_neighborFinset _ _).mp sx)
    have := cap x; omega
  obtain ⟨_,total,inside,_⟩ := frontier_88 G sat.prop order cap mass bad
  change (∑ x, δ x) = A.card at total
  have two := inside a ha
  change 2 ≤ ∑ x ∈ S, δ x at two
  have rem := sum_add_sum_compl S δ
  rw [total] at rem
  have budget := sum_congr (s₁ := S) rfl (fun x hx => Nat.sub_add_cancel (sl x hx))
  change (∑ x ∈ S, (δ x + G.degree x)) = ∑ _ ∈ S, 8 at budget
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at budget
  change (∑ x ∈ S, δ x) + w = _ at budget
  have budgetEq : w + A.card = D + 72 := by dsimp only [D]; omega
  have score : w ≤ 70 := by omega
  have adjBound {x y} (xy : G.Adj x y) : n x + n y ≤ 9 := by
    have u : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have l := card_le_card u; rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at l
  have sw (L : Finset V) (subl : L ⊆ Sᶜ) (il : Independent G L) :
      w + (∑ x ∈ L, G.degree x) ≤ 70 + 2 * ∑ x ∈ L, n x := by
    have dis : Disjoint S L := Finset.disjoint_left.mpr fun x sx lx => mem_compl.mp (subl lx) sx
    have e := transfer G S L dis ind il
    have fail : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ L)) := by by_contra! yes; exact bad ⟨_,yes⟩
    change _ + 2*(w + ∑ x ∈ L, G.degree x) = _ + 4*∑ x ∈ L, n x at e
    rw [mass] at e; clear * - fail e; omega
  have one {x} (ox : x ∈ Sᶜ) : w + G.degree x ≤ 70 + 2*n x := by
    simpa only [sum_singleton] using sw {x} (singleton_subset_iff.mpr ox)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
  have d8 (x : V) : 8 ≤ G.degree x + δ x := by dsimp [δ]; omega
  have near {x} (ox : x ∈ Sᶜ) : 3 ≤ n x := by
    have d := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) ox; have s := one ox; have v := d8 x
    change δ x ≤ D at d
    clear * - d s v budgetEq few; omega
  have adjacent {x y} (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) : G.Adj x y := by
    obtain ⟨ox,nx⟩ := mem_filter.mp hx; obtain ⟨oy,ny⟩ := mem_filter.mp hy
    by_contra no
    have subpair : ({x,y} : Finset V) ⊆ Sᶜ := insert_subset ox (singleton_subset_iff.mpr oy)
    have il : Independent G {x,y} := by
      intro i hi j hj; simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact no | exact fun e => no e.symm
    have s := sw {x,y} subpair il
    rw [sum_pair ne,sum_pair ne,nx,ny] at s
    have cost := sum_le_sum_of_subset_of_nonneg subpair (f := δ) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at cost
    change δ x + δ y ≤ D at cost
    have j := d8 x; have k := d8 y; clear * - s cost budgetEq few j k; omega
  have z2 : Z.card ≤ 2 := by
    by_contra! l
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp l
    exact sat.prop _ (is3Clique_triple_iff.mpr ⟨adjacent hx hy xy,adjacent hx hz xz,adjacent hy hz yz⟩)
  have allCost {x} (zx : x ∈ Z) : D + 4 ≤ δ x + A.card := by
    obtain ⟨ox,nx⟩ := mem_filter.mp zx
    have s := one ox; rw [nx] at s; have k := d8 x; clear * - s budgetEq k; omega
  have pairBudget (z : Z.card = 2) : D + 8 ≤ 2*A.card := by
    obtain ⟨x,y,xy,e⟩ := card_eq_two.mp z
    have hx : x ∈ Z := by simp [e]
    have hy : y ∈ Z := by simp [e]
    have subpair : ({x,y} : Finset V) ⊆ Sᶜ := by rw [← e]; exact filter_subset _ _
    have l := sum_le_sum_of_subset_of_nonneg subpair (f := δ) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair xy] at l
    change δ x + δ y ≤ D at l
    have u := allCost hx; have v := allCost hy; clear * - l u v; omega
  refine ⟨budgetEq,score,fun _ hx => near hx,z2,fun _ hx => allCost hx,pairBudget,sw,fun _ hx _ hy xy => adjacent hx hy xy,?_⟩
  intro x ox diff hi
  have outside : ¬ G.neighborFinset x ⊆ S := fun h => diff (equal_of_neighbor_subset G sat h)
  obtain ⟨y,yx,ys⟩ := not_subset.mp outside
  let R := G.neighborFinset x \ S
  have yr : y ∈ R := mem_sdiff.mpr ⟨yx,ys⟩
  have oneZ {v} (vr : v ∈ R) : n x = 6 ∧ v ∈ Z := by
    obtain ⟨vx,vs⟩ := mem_sdiff.mp vr
    have ov := mem_compl.mpr vs; have k := near ov
    have b := adjBound ((G.mem_neighborFinset _ _).mp vx)
    exact ⟨by omega,mem_filter.mpr ⟨ov,by omega⟩⟩
  have r1 : R.card ≤ 1 := by
    by_contra! two
    obtain ⟨u,v,ur,vr,uv⟩ := one_lt_card_iff.mp two
    exact neighbor_independent G sat.prop x u v (mem_sdiff.mp ur).1 (mem_sdiff.mp vr).1
      (adjacent (oneZ ur).2 (oneZ vr).2 uv)
  have nx := (oneZ yr).1
  have r := card_sdiff_add_card_inter (G.neighborFinset x) S; rw [G.card_neighborFinset_eq_degree] at r
  change R.card + n x = G.degree x at r
  have pos := card_pos.mpr ⟨y,yr⟩
  exact ⟨nx,by clear * - nx r pos r1; omega,⟨y,(oneZ yr).2⟩⟩

private theorem four_root_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    A.card = 4 → ∀ a ∈ A,
      (A.filter (fun x => G.neighborFinset x = G.neighborFinset a)).card = 3 := by
  classical
  intro A four a ha
  let S := G.neighborFinset a
  let C := A.filter (fun x => G.neighborFinset x = S)
  let δ (x : V) := 8 - G.degree x
  let n (x : V) := (mask G S x).card
  let w := ∑ x ∈ S, G.degree x
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  obtain ⟨budgetEq,scoreCap,near,z2,allCost,pairBudget,_,_,profile6⟩ :=
    root_switches_88 G sat order cap mass bad (four ▸ (by decide : 4 ≤ 5)) a ha
  let Z := Sᶜ.filter fun x => n x = 3
  change w + A.card = (∑ v ∈ Sᶜ, δ v) + 72 at budgetEq
  change w ≤ 70 at scoreCap
  change Z.card ≤ 2 at z2
  change ∀ x ∈ Sᶜ, 3 ≤ n x at near
  have outsideBudget : (∑ x ∈ Sᶜ, δ x) + 68 = w := by omega
  have score : 68 ≤ w ∧ w ≤ 70 := by omega
  have twoForcesZero (h : Z.card = 2) : (∑ v ∈ Sᶜ, δ v) = 0 := by
    have k := pairBudget h
    change (∑ v ∈ Sᶜ, δ v) + 8 ≤ 2*A.card at k
    omega
  have d8 (x : V) : 8 ≤ G.degree x + δ x := by dsimp [δ]; omega
  have profile {x} (ox : x ∈ Sᶜ) (diff : G.neighborFinset x ≠ S) : n x ≤ 5 := by
    by_contra! hi
    obtain ⟨nx,dx,y,hy⟩ := profile6 x ox diff hi
    have ny : n y = 3 := (mem_filter.mp hy).2
    have cost := allCost y hy
    change (∑ v ∈ Sᶜ, δ v) + 4 ≤ δ y + A.card at cost
    have xy : x ≠ y := fun eq => by have h : n x = 3 := eq ▸ ny; omega
    have pair : ({x,y} : Finset V) ⊆ Sᶜ := insert_subset ox (singleton_subset_iff.mpr (mem_filter.mp hy).1)
    have e := sum_le_sum_of_subset_of_nonneg pair (f := δ) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair xy] at e
    have d : δ x = 1 := by simp [δ,dx]
    clear * - cost d e four; omega
  let X := Sᶜ.filter fun x => n x = 5
  let Y := Sᶜ.filter fun x => n x = 4
  have inc := internal_sum G Sᶜ S
  have row (x) (sx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x ∈ Sᶜ, n x) = w at inc
  have tally (x) (ox : x ∈ Sᶜ) : n x + (if n x = 3 then 1 else 0) =
      4 + (if n x = 5 then 1 else 0) + (if G.neighborFinset x = S then 5 else 0) := by
    by_cases same : G.neighborFinset x = S
    · have nx : n x = 9 := by simp [n,mask,same,nine]
      simp [nx,same]
    · have h := profile ox same; have l := near _ ox
      have opts : n x = 3 ∨ n x = 4 ∨ n x = 5 := by omega
      rcases opts with e|e|e <;> simp [same,e]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    co,mul_zero,add_zero] at count
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x = S) = C := high_twins_eq G ia da ha
  rw [eqC] at count
  change w + Z.card = 13*4 + X.card + C.card*5 at count
  have ext := five_edges_outside G sat.prop S nine ind mass
  change 3*X.card + w ≤ 88 + ∑ x ∈ Sᶜ, δ x at ext
  have c3 : 3 ≤ C.card := by
    by_contra! smallC
    have only : C.card = 2 ∧ w = 68 ∧ Z.card = 0 ∧ X.card = 6 := by
      clear * - count ext outsideBudget score smallC; omega
    obtain ⟨c,w68,z0,x6⟩ := only
    have minFour (x) (ox : x ∈ Sᶜ) : 4 ≤ n x := by
      have l := near _ ox; by_contra! fail
      have z : x ∈ Z := mem_filter.mpr ⟨ox,by omega⟩
      have empty := card_eq_zero.mp z0; simp [empty] at z
    have clean (x) (ox : x ∈ Sᶜ) : 8 ≤ G.degree x := by
      have d := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) ox; have v := d8 x
      clear * - d v outsideBudget w68; omega
    have yRow (x) (ox : x ∈ Sᶜ) : (if n x = 4 then 1 else 0) +
        (if n x = 5 then 1 else 0) + (if G.neighborFinset x = S then 1 else 0) = (1:ℕ) := by
      by_cases same : G.neighborFinset x = S
      · have h : n x = 9 := by simp [n,mask,same,nine]
        simp [h,same]
      · have m := minFour x ox; have l := profile ox same
        rcases (show n x = 4 ∨ n x = 5 by omega) with h|h <;> simp [h,same]
    have par := sum_congr rfl yRow
    simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,mul_one,co] at par
    rw [eqC] at par
    change Y.card + X.card + C.card = 13 at par
    have y5 : Y.card = 5 := by omega
    exact crowded_fives G sat cap S nine minFour clean x6 y5
  change C.card = 3
  by_contra notThree
  have z : Z.card = 2 := by clear * - c3 notThree count score z2; omega
  have outZero := twoForcesZero z
  clear * - outZero outsideBudget score count z c3 notThree; omega

/-- For at most five high vertices, adding one edge either leaves at most
six highs, or its two endpoints are adjacent highs in the larger graph. -/
private theorem nonsaturated_few_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (few : (univ.filter (fun x => G.degree x = 9)).card ≤ 5)
    (sat : ¬Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  apply nonsaturated_single_edge G ht order cap (by omega) sat
  intro H hh hc added edgeForm
  by_cases many : 90 ≤ H.edgeFinset.card
  · exact degree_nine_from_90 H hh order hc many
  obtain ⟨u,v,form⟩ := edgeForm
  let A := univ.filter (fun x => G.degree x = 9)
  let B := univ.filter (fun x => H.degree x = 9)
  have old {x} (bx : x ∈ B) (xu : x ≠ u) (xv : x ≠ v) : x ∈ A := by
    have same : H.neighborFinset x = G.neighborFinset x := by
      ext y; simp only [SimpleGraph.mem_neighborFinset,form,sup_adj,edge_adj]; grind
    have dx := congrArg Finset.card same
    rw [H.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at dx
    exact mem_filter.mpr ⟨mem_univ _,dx ▸ (mem_filter.mp bx).2⟩
  by_cases both : u ∈ B ∧ v ∈ B
  · have uv : u ≠ v := by
      intro eq
      have same : H = G := by rw [form,eq,sup_edge_self]
      exact (Nat.lt_irrefl _) (same ▸ added)
    have edge : H.Adj u v := by rw [form]; exact Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,uv⟩)
    obtain ⟨c,h⟩ := adjacent_nines H hh order hc edge (mem_filter.mp both.1).2 (mem_filter.mp both.2).2
    exact ⟨c,h.trans (by decide)⟩
  have size (y : V) (sub : B ⊆ insert y A) : B.card ≤ 6 := by
    have l := (card_le_card sub).trans (card_insert_le y A)
    change A.card ≤ 5 at few; omega
  have limit : B.card ≤ 6 := by
    by_cases uh : u ∈ B
    · apply size u; intro x bx; by_cases xu : x = u
      · exact mem_insert.mpr (Or.inl xu)
      · exact mem_insert_of_mem (old bx xu (fun xv => both ⟨uh,xv ▸ bx⟩))
    · apply size v; intro x bx; by_cases xv : x = v
      · exact mem_insert.mpr (Or.inl xv)
      · exact mem_insert_of_mem (old bx (fun xu => uh (xu ▸ bx)) xv)
  apply degree_nine_89_except_seven H hh order hc (by omega)
  change B.card ≠ 7; omega

/-- Every 88-edge triangle-free graph on twenty-two vertices with maximum
degree nine and between one and four vertices of degree nine has a
seventeen-deletion cut. There is no hypothesis on open-neighborhood types. -/
theorem one_to_four_nines_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (pos : 0 < (univ.filter (fun x => G.degree x = 9)).card)
    (few : (univ.filter (fun x => G.degree x = 9)).card ≤ 4) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  · let A := univ.filter (fun x => G.degree x = 9)
    change A.card ≤ 4 at few
    by_cases small : A.card ≤ 3
    · exact few_high_saturated_88 G sat order cap mass pos small
    change ∃ c : V → Bool, lossOn G univ c ≤ 34
    by_contra bad
    have four : A.card = 4 := by omega
    have classes := four_root_88 G sat order cap mass bad four
    change ∀ a ∈ A, (A.filter (fun x => G.neighborFinset x = G.neighborFinset a)).card = 3 at classes
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have all (x) (hx : x ∈ A) : G.neighborFinset x = G.neighborFinset a :=
      one_class G (show A.card ≤ 5 by omega) (fun i hi => (classes i hi).ge) ha hx
    have eq : A.filter (fun x => G.neighborFinset x = G.neighborFinset a) = A := by
      ext x; simp only [mem_filter]; exact ⟨And.left,fun h => ⟨h,all x h⟩⟩
    have cs := classes a ha; rw [eq,four] at cs; contradiction
  exact nonsaturated_few_88 G ht order cap mass (few.trans (by decide)) sat

/-- Every high vertex in a saturated five-high obstruction has exactly one
or two other high vertices with the same open neighborhood. -/
theorem five_root_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    A.card = 5 → ∀ a ∈ A,
      let c := (A.filter (fun x => G.neighborFinset x = G.neighborFinset a)).card
      2 ≤ c ∧ c ≤ 3 := by
  classical
  intro A five a ha
  let S := G.neighborFinset a
  let C := A.filter (fun x => G.neighborFinset x = S)
  let δ (x : V) := 8 - G.degree x
  let n (x : V) := (mask G S x).card
  let w := ∑ x ∈ S, G.degree x
  have da (x) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have nine : S.card = 9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card = 13 := by rw [card_compl,order,nine]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  let Z := Sᶜ.filter (fun x => n x = 3)
  let X := Sᶜ.filter (fun x => n x = 5)
  let B := Sᶜ.filter (fun x => n x = 6)
  let D := ∑ x ∈ Sᶜ, δ x
  obtain ⟨balance,score,near,z2,cost,pairBudget,_,_,profile⟩ :=
    root_switches_88 G sat order cap mass bad five.le a ha
  change w + A.card = D + 72 at balance
  change w ≤ 70 at score
  change ∀ x ∈ Sᶜ, 3 ≤ n x at near
  change Z.card ≤ 2 at z2
  change ∀ x ∈ Z, D + 4 ≤ δ x + A.card at cost
  change Z.card = 2 → D + 8 ≤ 2*A.card at pairBudget
  change ∀ x ∈ Sᶜ, G.neighborFinset x ≠ S → 6 ≤ n x → n x = 6 ∧ G.degree x = 7 ∧ Z.Nonempty at profile
  have six {x} (bx : x ∈ B) : G.degree x = 7 ∧ Z.Nonempty := by
    obtain ⟨ox,nx⟩ := mem_filter.mp bx
    change n x = 6 at nx
    have diff : G.neighborFinset x ≠ S := fun h => by simp [n,mask,h,nine] at nx
    exact (profile x ox diff nx.ge).2
  have b1 : B.card ≤ 1 := by
    by_cases eb : B.Nonempty
    · obtain ⟨b,bb⟩ := eb
      obtain ⟨z,hz⟩ := (six bb).2
      have nb : z ∉ B := fun bz => by
        have l : n z = 3 := (mem_filter.mp hz).2
        have h : n z = 6 := (mem_filter.mp bz).2
        omega
      have sub : insert z B ⊆ Sᶜ := insert_subset (mem_filter.mp hz).1 (filter_subset _ _)
      have l := sum_le_sum_of_subset_of_nonneg sub (f := δ) (fun _ _ _ => Nat.zero_le _)
      have eq := sum_congr (s₁ := B) rfl (fun v bv => show δ v = 1 by simp [δ,(six bv).1])
      rw [sum_insert nb,eq,sum_const,Nat.nsmul_eq_mul,mul_one] at l
      change δ z + B.card ≤ D at l
      have c := cost z hz; clear * - c five l; omega
    · simp [not_nonempty_iff_eq_empty.mp eb]
  have inc := internal_sum G Sᶜ S
  have row (x) (sx : x ∈ S) : (mask G Sᶜ x).card = G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x ∈ Sᶜ, n x) = w at inc
  have tally (x) (ox : x ∈ Sᶜ) : n x + (if n x = 3 then 1 else 0) =
      4 + (if n x = 5 then 1 else 0) + (if n x = 6 then 2 else 0) +
      (if G.neighborFinset x = S then 5 else 0) := by
    by_cases same : G.neighborFinset x = S
    · have nx : n x = 9 := by simp [n,mask,same,nine]
      simp [nx,same]
    · have l := near x ox
      by_cases hi : 6 ≤ n x
      · have nx := (profile x ox same hi).1; simp [nx,same]
      · have opts : n x = 3 ∨ n x = 4 ∨ n x = 5 := by omega
        rcases opts with h|h|h <;> simp [h,same]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    co,mul_zero,add_zero] at count
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x = S) = C := high_twins_eq G ia da ha
  rw [eqC] at count
  change w + Z.card = 13*4 + X.card + B.card*2 + C.card*5 at count
  have ext := five_edges_outside G sat.prop S nine ind mass
  change 3*X.card + w ≤ 88 + D at ext
  change 2 ≤ C.card ∧ C.card ≤ 3
  constructor
  · clear * - count ext b1 balance five; omega
  · by_contra! big
    have pair : Z.card = 2 := by clear * - count score z2 big; omega
    have h := pairBudget pair
    clear * - count balance five h pair big; omega

/-- The five high vertices split into a pair and a triple of twins. Their two
distinct nine-vertex neighborhoods meet in either four or five vertices. -/
theorem five_twin_classes_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
    A.card = 5 → ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 2 ∧ (twins b).card = 3 ∧
      twins a ∪ twins b = A ∧ ((G.neighborFinset a ∩ G.neighborFinset b).card = 4 ∨
                              (G.neighborFinset a ∩ G.neighborFinset b).card = 5) := by
  classical
  intro A twins five
  have sizes := five_root_88 G sat order cap mass bad five
  change ∀ x ∈ A, 2 ≤ (twins x).card ∧ (twins x).card ≤ 3 at sizes
  have sep {x y : V} (ne : G.neighborFinset y ≠ G.neighborFinset x) : Disjoint (twins x) (twins y) :=
    disjoint_left.mpr fun _ hx hy => ne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  obtain ⟨i,ai⟩ := card_pos.mp (show 0 < A.card by omega)
  have ci := sizes i ai
  have complement := card_sdiff_of_subset (show twins i ⊆ A from filter_subset _ _)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A \ twins i).card by omega)
  obtain ⟨aj,noti⟩ := mem_sdiff.mp hj
  have cj := sizes j aj
  have dif : G.neighborFinset j ≠ G.neighborFinset i := fun e => noti (mem_filter.mpr ⟨aj,e⟩)
  have inside : twins i ∪ twins j ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have all : twins i ∪ twins j = A := by
    by_contra missing
    obtain ⟨v,av,out⟩ := not_subset.mp (fun sub => missing (Subset.antisymm inside sub))
    have ni : G.neighborFinset v ≠ G.neighborFinset i := fun e => out (mem_union_left _ (mem_filter.mpr ⟨av,e⟩))
    have nj : G.neighborFinset v ≠ G.neighborFinset j := fun e => out (mem_union_right _ (mem_filter.mpr ⟨av,e⟩))
    have h := card_le_card (show (twins i ∪ twins j) ∪ twins v ⊆ A from union_subset inside (filter_subset _ _))
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sep ni,sep nj⟩),card_union_of_disjoint (sep dif)] at h
    have c := sizes v av; omega
  have count := card_union_of_disjoint (sep dif)
  rw [all,five] at count
  obtain ⟨a,ha,b,hb,ca,cb,whole⟩ :
      ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 2 ∧ (twins b).card = 3 ∧ twins a ∪ twins b = A := by
    by_cases t : (twins i).card = 2
    · exact ⟨i,ai,j,aj,t,by omega,all⟩
    · exact ⟨j,aj,i,ai,by omega,by omega,(union_comm _ _).trans all⟩
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have dis : T ≠ S := by
    intro e
    have h : twins b = twins a := by change A.filter (fun x => G.neighborFinset x = T) = A.filter (fun x => G.neighborFinset x = S); rw [e]
    rw [h,ca] at cb; contradiction
  have outside (x) (hx : x ∈ A) : x ∈ Sᶜ := mem_compl.mpr fun v => ia a ha x hx ((G.mem_neighborFinset _ _).mp v)
  obtain ⟨balance,_,_,_,_,_,sw,_,profile⟩ := root_switches_88 G sat order cap mass bad five.le a ha
  let w := ∑ x ∈ S, G.degree x
  change w + A.card = _ at balance
  have wl : 67 ≤ w := by rw [five] at balance; omega
  have dg (x) (hx : x ∈ twins b) : G.degree x = 9 := (mem_filter.mp (mem_filter.mp hx).1).2
  have same (x) (hx : x ∈ twins b) : (mask G S x).card = (T ∩ S).card := by rw [mask,(mem_filter.mp hx).2]
  have tr := sw (twins b) (fun x hx => outside x (mem_filter.mp hx).1)
    (fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  change w + (∑ x ∈ twins b, G.degree x) ≤ 70 + 2*∑ x ∈ twins b, (mask G S x).card at tr
  rw [sum_congr rfl dg,sum_congr rfl same] at tr
  simp only [sum_const,cb,Nat.nsmul_eq_mul] at tr
  have upper : (T ∩ S).card ≤ 5 := by
    by_contra! big
    have h := (profile b (outside b hb) dis big).2.1
    have db : G.degree b = 9 := (mem_filter.mp hb).2
    omega
  refine ⟨a,ha,b,hb,ca,cb,whole,?_⟩
  change (S ∩ T).card = 4 ∨ (S ∩ T).card = 5
  rw [inter_comm]; clear * - tr wl upper; omega

/-- If a triangle-free graph on three vertices has four ordered edges, each
vertex has a neighbor in the triple. -/
private theorem nonisolated_three (U : Finset V) (three : U.card = 3)
    (edges : (∑ x ∈ U, (mask G U x).card) = 4) {x} (hx : x ∈ U) : 0 < (mask G U x).card := by
  classical
  by_contra! empty
  have e : mask G U x = ∅ := card_eq_zero.mp (by omega)
  have row (v) (hv : v ∈ U.erase x) : (mask G U v).card ≤ 1 := by
    have sub : mask G U v ⊆ (U.erase x).erase v := by
      intro y hy
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
      refine mem_erase.mpr ⟨edge.ne.symm,mem_erase.mpr ⟨?_,(mem_inter.mp hy).2⟩⟩
      intro eq; subst y
      have vx : v ∈ mask G U x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,(mem_erase.mp hv).2⟩
      simp [e] at vx
    have h := card_le_card sub
    simpa only [card_erase_of_mem hv,card_erase_of_mem hx,three] using h
  have l := sum_le_sum row
  rw [sum_const,card_erase_of_mem hx,three,Nat.nsmul_eq_mul] at l
  have s := sum_erase_add (s := U) (fun v => (mask G U v).card) hx
  rw [edges,e,card_empty] at s; omega

/-- If the second coordinates need two rows, at most one first coordinate
can exceed two. -/
private theorem three_row_cap (a b c i j k m : ℕ) (ab : a ≤ m) (bb : b ≤ m) (cb : c ≤ m)
    (ib : i ≤ m) (jb : j ≤ m) (kb : k ≤ m) (enough : m < i+j+k)
    (ai : 0 < i → a ≤ 2) (bj : 0 < j → b ≤ 2) (ck : 0 < k → c ≤ 2) :
    a+b+c ≤ m+4 := by
  by_cases hi : 0 < i <;> by_cases hj : 0 < j <;> by_cases hk : 0 < k <;> omega

private theorem three_row_obstruction (U : Finset V) (three : U.card = 3)
    (p q : V → ℕ) (ht : G.CliqueFree 3)
    (rows : ∀ x ∈ U, p x + (mask G U x).card ≤ 4 ∧ q x + (mask G U x).card ≤ 4 ∧
      (0 < q x → p x ≤ 2))
    (balance : 2*(∑ x ∈ U, q x) + (∑ x ∈ U, (mask G U x).card) = 12)
    (spread : (∑ x ∈ U, q x) + 4 ≤ ∑ x ∈ U, p x) : False := by
  classical
  let z := ∑ x ∈ U, (mask G U x).card
  have bound : z ≤ 4 := three_internal G ht U three
  have row (x) (hx : x ∈ U) : p x ≤ 4 ∧ q x ≤ 4 ∧ (0 < q x → p x ≤ 2) ∧
      (z = 4 → p x ≤ 3 ∧ q x ≤ 3) := by
    obtain ⟨a,b,c⟩ := rows x hx
    refine ⟨by omega,by omega,c,?_⟩
    intro h; have k := nonisolated_three G U three h hx; omega
  change 2*(∑ x ∈ U, q x) + z = 12 at balance
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp three
  have hi : i ∈ U := by simp [eq]
  have hj : j ∈ U := by simp [eq]
  have hk : k ∈ U := by simp [eq]
  have ri := row i hi; have rj := row j hj; have rk := row k hk
  have ini : i ∉ ({j,k} : Finset V) := by simp [ij,ik]
  rw [eq,sum_insert ini,sum_pair jk] at balance
  rw [eq,sum_insert ini,sum_pair jk,sum_insert ini,sum_pair jk] at spread
  have capSum (m : ℕ) (pi : p i ≤ m) (pj : p j ≤ m) (pk : p k ≤ m)
      (qi : q i ≤ m) (qj : q j ≤ m) (qk : q k ≤ m) (enough : m < q i + q j + q k) :
      p i + p j + p k ≤ m+4 :=
    three_row_cap _ _ _ _ _ _ m pi pj pk qi qj qk enough ri.2.2.1 rj.2.2.1 rk.2.2.1
  by_cases full : z = 4
  · obtain ⟨pi,qi⟩ := ri.2.2.2 full
    obtain ⟨pj,qj⟩ := rj.2.2.2 full
    obtain ⟨pk,qk⟩ := rk.2.2.2 full
    have enough : 3 < q i + q j + q k := by clear * - balance full; omega
    have cap := capSum 3 pi pj pk qi qj qk enough
    clear * - cap balance full spread; omega
  · have enough : 4 < q i + q j + q k := by clear * - full balance bound; omega
    have cap := capSum 4 ri.1 rj.1 rk.1 ri.2.1 rj.2.1 rk.2.1 enough
    clear * - cap enough spread; omega

/-- In a maximal five-high counterexample at 88 edges the pair and the triple
have exactly five common neighbors. -/
theorem five_common_neighbors_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let twins (a : V) := A.filter fun x => G.neighborFinset x = G.neighborFinset a
    A.card = 5 → ∃ a ∈ A, ∃ b ∈ A, (twins a).card = 2 ∧ (twins b).card = 3 ∧
      twins a ∪ twins b = A ∧ (G.neighborFinset a ∩ G.neighborFinset b).card = 5 := by
  classical
  intro A twins five
  obtain ⟨a,ha,b,hb,cx,cy,whole,over⟩ := five_twin_classes_88 G sat order cap mass bad five
  refine ⟨a,ha,b,hb,cx,cy,whole,?_⟩
  rcases over with four|yes
  swap
  · exact yes
  exfalso
  let δ (x : V) := 8 - G.degree x
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have low {x} (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have nd := mt (da x).mpr (mem_compl.mp hx); have h := cap x; omega
  let X := twins a
  let Y := twins b
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  let F := S ∩ T
  let P := S \ T
  let Q := T \ S
  let U := Aᶜ \ (S ∪ T)
  change X.card = 2 at cx
  change Y.card = 3 at cy
  change X ∪ Y = A at whole
  change F.card = 4 at four
  have ns := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nt := (G.card_neighborFinset_eq_degree b).trans ((da b).mp hb)
  change S.card = 9 at ns
  change T.card = 9 at nt
  have lowN {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v hv x ax ((G.mem_neighborFinset _ _).mp hx)
  have sl : S ⊆ Aᶜ := lowN ha
  have tl : T ⊆ Aᶜ := lowN hb
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have dif : S ≠ T := by intro eq; change (S ∩ T).card = 4 at four; rw [eq,inter_self,nt] at four; contradiction
  have xa : X ⊆ A := filter_subset _ _
  have ya : Y ⊆ A := filter_subset _ _
  have sx (z) (hx : z ∈ X) : G.neighborFinset z = S := (mem_filter.mp hx).2
  have ty (z) (hy : z ∈ Y) : G.neighborFinset z = T := (mem_filter.mp hy).2
  obtain ⟨rp,rq,rf,ru⟩ := class_rows G whole dif sl tl indS indT xa ya sx ty
  rw [cx] at rp
  rw [cy] at rq
  rw [five] at rf
  change ∀ x ∈ P, G.degree x = 2 + (mask G Q x).card + (mask G U x).card at rp
  change ∀ x ∈ Q, G.degree x = 3 + (mask G P x).card + (mask G U x).card at rq
  change ∀ x ∈ F, G.degree x = 5 + (mask G U x).card at rf
  change ∀ x ∈ U, G.degree x = (mask G F x).card + (mask G P x).card + (mask G Q x).card + (mask G U x).card at ru
  have noHigh {u} (hu : u ∈ U) : G.neighborFinset u ⊆ Aᶜ := by
    intro v vu; refine mem_compl.mpr fun av => (mem_sdiff.mp hu).2 ?_
    have uv := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vu).symm
    rw [← whole] at av; rcases mem_union.mp av with vx|vy
    · rw [sx v vx] at uv; exact mem_union_left _ uv
    · rw [ty v vy] at uv; exact mem_union_right _ uv
  have Fp : F ∪ P = S := by ext; simp [F,P]; tauto
  have Fq : F ∪ Q = T := by ext; simp [F,Q]; tauto
  have dp : Disjoint F P := disjoint_left.mpr fun _ f p => (mem_sdiff.mp p).2 (mem_inter.mp f).2
  have dq : Disjoint F Q := disjoint_left.mpr fun _ f q => (mem_sdiff.mp q).2 (mem_inter.mp f).1
  have ms (v) : (mask G S v).card = (mask G F v).card + (mask G P v).card :=
    Fp ▸ mask_add G v F P dp
  have mt (v) : (mask G T v).card = (mask G F v).card + (mask G Q v).card :=
    Fq ▸ mask_add G v F Q dq
  have psize := card_union_of_disjoint dp
  have qsize := card_union_of_disjoint dq
  rw [Fp,ns] at psize
  rw [Fq,nt] at qsize
  have ucount := card_sdiff_of_subset (union_subset sl tl)
  change U.card = _ at ucount
  rw [card_compl,order,five] at ucount
  have uncount := card_union_add_card_inter S T
  change _ + F.card = _ at uncount
  have uS {u} (hu : u ∈ U) : u ∉ S := fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h)
  have uT {u} (hu : u ∈ U) : u ∉ T := fun h => (mem_sdiff.mp hu).2 (mem_union_right _ h)
  have ul : U ⊆ Aᶜ := sdiff_subset
  have three : U.card = 3 := by omega
  have p5 : P.card = 5 := by omega
  have q5 : Q.card = 5 := by omega
  let w (I : Finset V) := ∑ i ∈ I, G.degree i
  have info (v) (hv : v ∈ A) (I : Finset V) (eqI : I = G.neighborFinset v)
      (Z : Finset V) (za : Z ⊆ A) (hsize : 2 ≤ Z.card)
      (nz : ∀ z ∈ Z, (mask G I z).card = 4) :
      w I + A.card = (∑ x ∈ Iᶜ, δ x) + 72 ∧ w I + Z.card ≤ 70 ∧
      (∀ u ∈ U, u ∉ I → G.degree u = 8 → 4 ≤ (mask G I u).card) ∧
      ∀ x ∈ Iᶜ, 3 ≤ (mask G I x).card := by
    subst I
    let I := G.neighborFinset v
    obtain ⟨budget,_,near,_,_,_,sw,_,_⟩ := root_switches_88 G sat order cap mass bad five.le v hv
    change w I + A.card = (∑ x ∈ Iᶜ, δ x) + 72 at budget
    have sep {x} (hx : x ∈ A) : x ∈ Iᶜ := mem_compl.mpr fun m => ia v hv x hx ((G.mem_neighborFinset _ _).mp m)
    have out : Z ⊆ Iᶜ := fun x hx => sep (za hx)
    have iz : Independent G Z := fun x hx y hy => ia x (za hx) y (za hy)
    have dz (z) (hz : z ∈ Z) := (da z).mp (za hz)
    have e := sw Z out iz
    change w I + (∑ z ∈ Z, G.degree z) ≤ 70 + 2*∑ z ∈ Z, (mask G I z).card at e
    rw [sum_congr rfl dz,sum_congr rfl nz] at e
    simp only [sum_const,Nat.nsmul_eq_mul] at e
    have scoreBound : w I + Z.card ≤ 70 := by clear * - e; omega
    refine ⟨budget,scoreBound,?_,near⟩
    intro u hu ui reg
    have uz : u ∉ Z := fun h => mem_compl.mp (ul hu) (za h)
    have ij : Independent G (insert u Z) := by
      intro i hi j hj; rcases mem_insert.mp hi with ih|ih <;> rcases mem_insert.mp hj with jh|jh
      · subst i; subst j; exact G.loopless.irrefl _
      · subst i; exact fun e => mem_compl.mp (noHigh hu ((G.mem_neighborFinset _ _).mpr e)) (za jh)
      · subst j; exact fun e => mem_compl.mp (noHigh hu ((G.mem_neighborFinset _ _).mpr e.symm)) (za ih)
      · exact iz _ ih _ jh
    have h := sw (insert u Z) (insert_subset (mem_compl.mpr ui) out) ij
    change w I + (∑ z ∈ insert u Z, G.degree z) ≤ 70 + 2*∑ z ∈ insert u Z, (mask G I z).card at h
    rw [sum_insert uz,sum_insert uz,sum_congr rfl dz,sum_congr rfl nz,reg] at h
    simp only [sum_const,Nat.nsmul_eq_mul] at h
    change 4 ≤ (mask G I u).card
    clear * - h budget hsize five; omega
  have ov : (T ∩ S).card = 4 := by rw [inter_comm]; exact four
  obtain ⟨dS,swS,nS,rawS⟩ := info a ha S rfl Y ya (by omega) (fun z hz => by rw [mask,ty z hz,ov])
  obtain ⟨_,swT,nT,_⟩ := info b hb T rfl X xa (by omega) (fun z hz => by rw [mask,sx z hz]; exact four)
  have wS : w S = 67 := by omega
  have wT : w T ≤ 68 := by omega
  have reg {v} (lo : v ∈ Aᶜ) (out : v ∉ S) : G.degree v = 8 := by
    have h := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_compl.mpr out)
    change 8 - G.degree v ≤ ∑ x ∈ Sᶜ, δ x at h
    have d := low lo; clear * - h d dS wS five; omega
  have dQ (x) (hx : x ∈ Q) := reg (tl (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
  have dU (x) (hx : x ∈ U) := reg (ul hx) (uS hx)
  let p := ∑ x ∈ U, (mask G P x).card
  let q := ∑ x ∈ U, (mask G Q x).card
  let f := ∑ x ∈ U, (mask G F x).card
  let z := ∑ x ∈ U, (mask G U x).card
  have sp := sum_congr (s₁ := P) rfl rp
  have sq := sum_congr (s₁ := Q) rfl rq
  have sf := sum_congr (s₁ := F) rfl rf
  have su := sum_congr (s₁ := U) rfl ru
  rw [sum_congr rfl dQ] at sq
  rw [sum_congr rfl dU] at su
  simp only [sum_add_distrib,sum_const,p5,q5,three,four,Nat.nsmul_eq_mul] at sp sq sf su
  rw [internal_sum G P U] at sp
  rw [internal_sum G Q P,internal_sum G Q U] at sq
  rw [internal_sum G F U] at sf
  let e := ∑ x ∈ P, (mask G Q x).card
  change w P = 5*2 + e + p at sp
  change 5*8 = 5*3 + e + q at sq
  change w F = 4*5 + f at sf
  change 3*8 = f + p + q + z at su
  have splitS := sum_union (f := fun x => G.degree x) dp
  have splitT := sum_union (f := fun x => G.degree x) dq
  rw [Fp] at splitS; rw [Fq,sum_congr rfl dQ,sum_const,q5,Nat.nsmul_eq_mul] at splitT
  change w S = w F + w P at splitS
  change w T = w F + 5*8 at splitT
  have balance : 2*q + z = 12 := by clear * - sp sq sf su splitS wS; omega
  have spread : q + 4 ≤ p := by clear * - sp sq sf splitS splitT wS wT; omega
  apply three_row_obstruction G U three (fun i => (mask G P i).card) (fun i => (mask G Q i).card) sat.prop _ balance spread
  intro u hu
  have du := ru u hu; rw [dU u hu] at du
  have s := nS u hu (uS hu) (dU u hu); rw [ms] at s
  have t := nT u hu (uT hu) (dU u hu); rw [mt] at t
  refine ⟨by clear * - du t; omega,by clear * - du s; omega,?_⟩
  intro positive
  obtain ⟨v,vu⟩ := card_pos.mp positive
  have vq := (mem_inter.mp vu).2
  have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp vu).1
  have lowP := rawS v (mem_compl.mpr (mem_sdiff.mp vq).2)
  have noF : mask G F v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    indT v (mem_sdiff.mp vq).1 x (mem_inter.mp (mem_inter.mp hx).2).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
  rw [ms,noF,card_empty,zero_add] at lowP
  have j := card_le_card (show mask G P u ∪ mask G P v ⊆ P from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G sat.prop P edge),p5] at j
  omega

private theorem loss_by_sides (W : Finset V) :
    lossOn G univ (fun x => decide (x ∈ W)) =
      (∑ x ∈ W, (mask G W x).card) + ∑ x ∈ Wᶜ, (mask G Wᶜ x).card := by
  classical
  let c := fun x => decide (x ∈ W)
  have hits (L : Finset V) (x : V) : (∑ y ∈ L, arc G x y) = (mask G L x).card := by
    rw [show mask G L x = L.filter (G.Adj x) by ext; simp [mask,and_comm]]; simp [arc]
  have row (x : V) : (∑ y, mono G c x y) =
      if x ∈ W then (mask G W x).card else (mask G Wᶜ x).card := by
    rw [← sum_add_sum_compl W (mono G c x)]
    by_cases hx : x ∈ W
    · have a := sum_congr (s₁ := W) rfl (fun y hy => show mono G c x y = arc G x y by simp [mono,c,hx,hy,arc])
      have b := sum_eq_zero (s := Wᶜ) (fun y hy => show mono G c x y = 0 by simp [mono,c,hx,mem_compl.mp hy])
      rw [a,b,hits,if_pos hx,add_zero]
    · have a := sum_eq_zero (s := W) (fun y hy => show mono G c x y = 0 by simp [mono,c,hx,hy])
      have b := sum_congr (s₁ := Wᶜ) rfl (fun y hy => show mono G c x y = arc G x y by simp [mono,c,hx,mem_compl.mp hy,arc])
      rw [a,b,hits,if_neg hx,zero_add]
  change (∑ x, ∑ y, mono G c x y) = _
  rw [← sum_add_sum_compl W (fun x => ∑ y, mono G c x y)]
  rw [sum_congr rfl (fun x (hx : x ∈ W) => (row x).trans (if_pos hx)),
      sum_congr rfl (fun x (hx : x ∈ Wᶜ) => (row x).trans (if_neg (mem_compl.mp hx)))]

/-- Color the union of two independent neighborhoods together. The internal
edges there run between their two differences. On the other side only the
uncovered low vertices can have internal edges. -/
private theorem two_side_loss {A S T : Finset V} (isS : Independent G S) (isT : Independent G T)
    (cover : ∀ x ∈ A, G.neighborFinset x ⊆ S ∪ T) (outside : A ⊆ (S ∪ T)ᶜ) :
    let P := S \ T
    let Q := T \ S
    let U := Aᶜ \ (S ∪ T)
    lossOn G univ (fun x => decide (x ∈ S ∪ T)) =
      2*(∑ x ∈ P, (mask G Q x).card) + ∑ x ∈ U, (mask G U x).card := by
  classical
  intro P Q U
  let W := S ∪ T
  let F := S ∩ T
  have fp : F ∪ P = S := by ext; simp [F,P]; tauto
  have wq : S ∪ Q = W := by ext; simp [W,Q]
  have rest : A ∪ U = Wᶜ := by ext x; have a := @outside x; simp [U,W] at *; tauto
  have df : Disjoint F P := disjoint_left.mpr fun _ f p => (mem_sdiff.mp p).2 (mem_inter.mp f).2
  have dq : Disjoint S Q := disjoint_left.mpr fun _ s q => (mem_sdiff.mp q).2 s
  have da : Disjoint A U := disjoint_left.mpr fun _ a u => mem_compl.mp (mem_sdiff.mp u).1 a
  have onS {x} (sx : x ∈ S) : mask G W x = mask G Q x := by
    ext y; constructor
    · intro m
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      have ns : y ∉ S := fun hy => isS x sx y hy edge
      exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp m).2).resolve_left ns,ns⟩⟩
    · intro m; exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_right _ (mem_sdiff.mp (mem_inter.mp m).2).1⟩
  have onT {x} (tx : x ∈ T) : mask G W x = mask G P x := by
    ext y; constructor
    · intro m
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      have nt : y ∉ T := fun hy => isT x tx y hy edge
      exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp m).2).resolve_right nt,nt⟩⟩
    · intro m; exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_sdiff.mp (mem_inter.mp m).2).1⟩
  have zeroF {x} (fx : x ∈ F) : mask G W x = ∅ := by
    rw [onS (mem_inter.mp fx).1]; apply eq_empty_iff_forall_notMem.mpr; intro y m
    exact isT x (mem_inter.mp fx).2 y (mem_sdiff.mp (mem_inter.mp m).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have zeroA {x} (ax : x ∈ A) : mask G Wᶜ x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ m => mem_compl.mp (mem_inter.mp m).2 (cover x ax (mem_inter.mp m).1)
  have onU {x} (ux : x ∈ U) : mask G Wᶜ x = mask G U x := by
    ext y; constructor
    · intro m
      have notA : y ∉ A := fun ay => (mem_sdiff.mp ux).2 (cover y ay ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm))
      exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨mem_compl.mpr notA,mem_compl.mp (mem_inter.mp m).2⟩⟩
    · intro m; exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_compl.mpr (mem_sdiff.mp (mem_inter.mp m).2).2⟩
  have left : (∑ x ∈ W, (mask G W x).card) = 2*(∑ x ∈ P, (mask G Q x).card) := by
    calc
      _ = (∑ x ∈ S, (mask G W x).card) + ∑ x ∈ Q, (mask G W x).card :=
        wq ▸ sum_union dq
      _ = ((∑ x ∈ F, (mask G W x).card) + ∑ x ∈ P, (mask G W x).card) +
          ∑ x ∈ Q, (mask G W x).card := by rw [← sum_union df,fp]
      _ = _ := by
        rw [sum_eq_zero (fun x hx => show (mask G W x).card = 0 by rw [zeroF hx,card_empty]),
            sum_congr rfl (fun x (hx : x ∈ P) => congrArg Finset.card (onS (mem_sdiff.mp hx).1)),
            sum_congr rfl (fun x (hx : x ∈ Q) => congrArg Finset.card (onT (mem_sdiff.mp hx).1)),
            internal_sum G Q P]; omega
  have right : (∑ x ∈ Wᶜ, (mask G Wᶜ x).card) = ∑ x ∈ U, (mask G U x).card := by
    calc
      _ = (∑ x ∈ A, (mask G Wᶜ x).card) + ∑ x ∈ U, (mask G Wᶜ x).card := rest ▸ sum_union da
      _ = _ := by
        rw [sum_eq_zero (fun x hx => show (mask G Wᶜ x).card = 0 by rw [zeroA hx,card_empty]),
            sum_congr rfl (fun x (hx : x ∈ U) => congrArg Finset.card (onU hx)),zero_add]
  exact (loss_by_sides G W).trans (congrArg₂ (·+·) left right)

/-- With at most one missing pair across two four-sets, the residual edges
form a star with at most two leaves as soon as a vertex meets both sets. -/
private theorem star_two (ht : G.CliqueFree 3) (F P Q U : Finset V) (f5 : F.card = 5)
    (p₀ q₀ : V) (unique : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q → p = p₀ ∧ q = q₀)
    (near : ∀ u ∈ U, 3 ≤ (mask G F u).card + (mask G P u).card ∧
                        3 ≤ (mask G F u).card + (mask G Q u).card)
    (three : ∀ J ∈ ({P,Q} : Finset (Finset V)), ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      (mask G F u).card + (mask G J u).card = 3 →
      (mask G F v).card + (mask G J v).card = 3 → G.Adj u v) :
    (∑ x ∈ U, (mask G U x).card) ≤ 4 := by
  classical
  let f (u : V) := (mask G F u).card
  let mixed (u : V) := (mask G P u).Nonempty ∧ (mask G Q u).Nonempty
  have singles {u} (m : mixed u) : mask G P u = {p₀} ∧ mask G Q u = {q₀} := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := m
    have coinc {i j} (ip : i ∈ mask G P u) (jq : j ∈ mask G Q u) : i = p₀ ∧ j = q₀ :=
      unique _ (mem_inter.mp ip).2 _ (mem_inter.mp jq).2
        (neighbor_independent G ht u i j (mem_inter.mp ip).1 (mem_inter.mp jq).1)
    exact ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨(coinc hp hq).1 ▸ hp,fun i h => (coinc h hq).1⟩,
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(coinc hp hq).2 ▸ hq,fun j h => (coinc hp h).2⟩⟩
  have common {u} (m : mixed u) : G.Adj p₀ u := by
    have v : p₀ ∈ mask G P u := (singles m).1 ▸ mem_singleton_self _
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp v).1).symm
  have bounds {u} (hu : u ∈ U) : (mixed u → 2 ≤ f u) ∧ (¬mixed u → 3 ≤ f u) := by
    obtain ⟨a,b⟩ := near u hu
    change 3 ≤ f u + _ at a b
    constructor
    · intro m; rw [(singles m).1,card_singleton] at a; omega
    · intro no
      by_cases ep : (mask G P u).Nonempty
      · have eq := not_nonempty_iff_eq_empty.mp (fun eq => no ⟨ep,eq⟩)
        rw [eq,card_empty,add_zero] at b; exact b
      · rw [not_nonempty_iff_eq_empty.mp ep,card_empty,add_zero] at a; exact a
  have orient {u v} (hu : u ∈ U) (hv : v ∈ U) (edge : G.Adj u v) :
      (mixed u ∧ f u = 2 ∧ ¬mixed v ∧ f v = 3) ∨ (mixed v ∧ f v = 2 ∧ ¬mixed u ∧ f u = 3) := by
    have e := card_le_card (show mask G F u ∪ mask G F v ⊆ F from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G ht F edge),f5] at e
    change f u + f v ≤ 5 at e
    by_cases mu : mixed u <;> by_cases mv : mixed v
    · exact (neighbor_independent G ht p₀ u v ((G.mem_neighborFinset _ _).mpr (common mu))
        ((G.mem_neighborFinset _ _).mpr (common mv)) edge).elim
    · have a := (bounds hu).1 mu; have b := (bounds hv).2 mv
      exact Or.inl ⟨mu,by omega,mv,by omega⟩
    · have a := (bounds hu).2 mu; have b := (bounds hv).1 mv
      exact Or.inr ⟨mv,by omega,mu,by omega⟩
    · have a := (bounds hu).2 mu; have b := (bounds hv).2 mv; omega
  by_cases center : ∃ c ∈ U, mixed c ∧ f c = 2
  swap
  · have empty (x) (hx : x ∈ U) : mask G U x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro y hy
      rcases orient hx (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) with h|h
      · exact center ⟨x,hx,h.1,h.2.1⟩
      · exact center ⟨y,(mem_inter.mp hy).2,h.1,h.2.1⟩
    simp [sum_eq_zero (s := U) (fun x hx => show (mask G U x).card = 0 by rw [empty x hx,card_empty])]
  obtain ⟨c,hc,mc,fc⟩ := center
  have only {x} (hx : x ∈ U) (mx : mixed x) (fx : f x = 2) : x = c := by
    by_contra ne
    have i := three P (by simp) x hx c hc ne
    change (f x + (mask G P x).card = 3) → (f c + (mask G P c).card = 3) → _ at i
    rw [fx,fc,(singles mx).1,(singles mc).1,card_singleton] at i
    exact neighbor_independent G ht p₀ x c ((G.mem_neighborFinset _ _).mpr (common mx))
      ((G.mem_neighborFinset _ _).mpr (common mc)) (i rfl rfl)
  let L := mask G U c
  have leaf {x} (lx : x ∈ L) : ¬mixed x ∧ f x = 3 := by
    rcases orient hc (mem_inter.mp lx).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp lx).1) with h|h
    · exact h.2.2
    · exact (h.2.2.1 mc).elim
  have atMost (J : Finset V) (hj : J ∈ ({P,Q} : Finset (Finset V))) :
      (L.filter (fun x => mask G J x = ∅)).card ≤ 1 := by
    apply card_le_one.mpr; intro x hx y hy; by_contra ne
    obtain ⟨xl,xe⟩ := mem_filter.mp hx
    obtain ⟨yl,ye⟩ := mem_filter.mp hy
    have a := three J hj x (mem_inter.mp xl).2 y (mem_inter.mp yl).2 ne
    change (f x + _ = 3) → (f y + _ = 3) → _ at a
    rw [(leaf xl).2,(leaf yl).2,xe,ye,card_empty] at a
    exact neighbor_independent G ht c x y (mem_inter.mp xl).1 (mem_inter.mp yl).1 (a rfl rfl)
  have cover : L ⊆ L.filter (fun x => mask G P x = ∅) ∪ L.filter (fun x => mask G Q x = ∅) := by
    intro x lx
    by_cases m : (mask G P x).Nonempty
    · exact mem_union_right _ (mem_filter.mpr ⟨lx,not_nonempty_iff_eq_empty.mp (fun n => (leaf lx).1 ⟨m,n⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨lx,not_nonempty_iff_eq_empty.mp m⟩)
  have small : L.card ≤ 2 := by
    have h := (card_le_card cover).trans (card_union_le _ _)
    have i := atMost P (by simp); have j := atMost Q (by simp); clear * - h i j; omega
  have sub (x) (hx : x ∈ U.erase c) : mask G U x ⊆ mask G {c} x := by
    intro y hy
    have xu := (mem_erase.mp hx).2; have yu := (mem_inter.mp hy).2
    rcases orient xu yu ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) with h|h
    · exact ((mem_erase.mp hx).1 (only xu h.1 h.2.1)).elim
    · exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_singleton.mpr (only yu h.1 h.2.1)⟩
  have l := sum_le_sum (fun x hx => card_le_card (sub x hx))
  have k := sum_le_sum_of_subset_of_nonneg (erase_subset c U)
    (f := fun x => (mask G {c} x).card) (fun _ _ _ => Nat.zero_le _)
  have m := internal_sum G U {c}; rw [sum_singleton] at m
  have t := sum_erase_add (s := U) (fun x => (mask G U x).card) hc
  change (mask G U c).card ≤ 2 at small
  clear * - l k m t small; omega

/-- Five high vertices also give the seventeen-deletion cut in a maximal
triangle-free graph at 88 edges. -/
private theorem five_saturated_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (five : (univ.filter (fun x => G.degree x = 9)).card = 5) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let twins (a : V) := A.filter (fun v => G.neighborFinset v = G.neighborFinset a)
  change A.card = 5 at five
  obtain ⟨a,ha,b,hb,_,_,whole,fiveF⟩ := five_common_neighbors_88 G sat order cap mass bad five
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  let X := twins a
  let Y := twins b
  let S := G.neighborFinset a
  let T := G.neighborFinset b
  let F := S ∩ T
  let P := S \ T
  let Q := T \ S
  let U := Aᶜ \ (S ∪ T)
  change X ∪ Y = A at whole
  change F.card = 5 at fiveF
  have ns := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have nt := (G.card_neighborFinset_eq_degree b).trans ((da b).mp hb)
  change S.card = 9 at ns
  change T.card = 9 at nt
  have lowN {v} (hv : v ∈ A) : G.neighborFinset v ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v hv x ax ((G.mem_neighborFinset _ _).mp hx)
  have sl : S ⊆ Aᶜ := lowN ha
  have tl : T ⊆ Aᶜ := lowN hb
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indT : Independent G T := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have cover (x) (hx : x ∈ A) : G.neighborFinset x ⊆ S ∪ T := by
    rw [← whole] at hx; rcases mem_union.mp hx with h|h
    · rw [show G.neighborFinset x = S from (mem_filter.mp h).2]; exact subset_union_left
    · rw [show G.neighborFinset x = T from (mem_filter.mp h).2]; exact subset_union_right
  have outA : A ⊆ (S ∪ T)ᶜ := fun x hx => mem_compl.mpr fun e =>
    mem_compl.mp (union_subset sl tl e) hx
  have cost := two_side_loss G indS indT cover outA
  have Fp : F ∪ P = S := by ext; simp [F,P]; tauto
  have Fq : F ∪ Q = T := by ext; simp [F,Q]; tauto
  have dp : Disjoint F P := disjoint_left.mpr fun _ f p => (mem_sdiff.mp p).2 (mem_inter.mp f).2
  have dq : Disjoint F Q := disjoint_left.mpr fun _ f q => (mem_sdiff.mp q).2 (mem_inter.mp f).1
  have ms (v) : (mask G S v).card = (mask G F v).card + (mask G P v).card :=
    Fp ▸ mask_add G v F P dp
  have mt (v) : (mask G T v).card = (mask G F v).card + (mask G Q v).card :=
    Fq ▸ mask_add G v F Q dq
  have psize := card_union_of_disjoint dp
  have qsize := card_union_of_disjoint dq
  rw [Fp,ns] at psize
  rw [Fq,nt] at qsize
  have p4 : P.card = 4 := by omega
  have q4 : Q.card = 4 := by omega
  let e := ∑ x ∈ P, (mask G Q x).card
  let z := ∑ x ∈ U, (mask G U x).card
  change lossOn G univ (fun x => decide (x ∈ S ∪ T)) = 2*e + z at cost
  have fail : 34 < 2*e + z := by by_contra! h; exact bad ⟨_,cost.le.trans h⟩
  obtain ⟨_,_,nearS,_,_,_,_,triS,_⟩ := root_switches_88 G sat order cap mass bad five.le a ha
  obtain ⟨_,_,nearT,_,_,_,_,triT,_⟩ := root_switches_88 G sat order cap mass bad five.le b hb
  have noF {v} (vS : v ∈ S) : mask G F v = ∅ := eq_empty_iff_forall_notMem.mpr fun _ y =>
    indS v vS _ (mem_inter.mp (mem_inter.mp y).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp y).1)
  have noFT {v} (vT : v ∈ T) : mask G F v = ∅ := eq_empty_iff_forall_notMem.mpr fun _ y =>
    indT v vT _ (mem_inter.mp (mem_inter.mp y).2).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp y).1)
  have bound (L : Finset V) (x : V) : (mask G L x).card ≤ L.card := card_le_card inter_subset_right
  have ub := sum_le_sum (s := P) (fun x _ => bound Q x)
  rw [sum_const,p4,q4,Nat.nsmul_eq_mul] at ub
  change e ≤ 4*4 at ub
  have neigh (u) (hu : u ∈ U) : 3 ≤ (mask G F u).card + (mask G P u).card ∧
                                3 ≤ (mask G F u).card + (mask G Q u).card := by
    have nsu : u ∉ S := fun m => (mem_sdiff.mp hu).2 (mem_union_left _ m)
    have ntu : u ∉ T := fun m => (mem_sdiff.mp hu).2 (mem_union_right _ m)
    exact ⟨(ms u) ▸ nearS u (mem_compl.mpr nsu),(mt u) ▸ nearT u (mem_compl.mpr ntu)⟩
  have triangle (J) (hj : J ∈ ({P,Q} : Finset (Finset V))) (u) (hu : u ∈ U) (v) (hv : v ∈ U)
      (diff : u ≠ v) (u3 : (mask G F u).card + (mask G J u).card = 3)
      (v3 : (mask G F v).card + (mask G J v).card = 3) : G.Adj u v := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact triS u (mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_sdiff.mp hu).2 (mem_union_left _ m)),(ms u).trans u3⟩)
        v (mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_sdiff.mp hv).2 (mem_union_left _ m)),(ms v).trans v3⟩) diff
    · exact triT u (mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_sdiff.mp hu).2 (mem_union_right _ m)),(mt u).trans u3⟩)
        v (mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_sdiff.mp hv).2 (mem_union_right _ m)),(mt v).trans v3⟩) diff
  have mix : ∃ u ∈ U, (mask G P u).Nonempty ∧ (mask G Q u).Nonempty := by
    by_contra none
    have atLeast (x) (hx : x ∈ U) : 3 ≤ (mask G F x).card := by
      obtain ⟨a,b⟩ := neigh x hx
      by_cases m : (mask G P x).Nonempty
      · have empty := not_nonempty_iff_eq_empty.mp (fun h => none ⟨x,hx,m,h⟩)
        simpa only [empty,card_empty,add_zero] using b
      · simpa only [not_nonempty_iff_eq_empty.mp m,card_empty,add_zero] using a
    have empty (x) (hx : x ∈ U) : mask G U x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro y m
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      have l := card_le_card (show mask G F x ∪ mask G F y ⊆ F from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G sat.prop F edge),fiveF] at l
      have a := atLeast x hx; have b := atLeast y (mem_inter.mp m).2; omega
    have zz : z = 0 := sum_eq_zero fun x hx => by rw [empty x hx,card_empty]
    clear * - zz ub fail; omega
  obtain ⟨u,_,⟨p₀,pu⟩,⟨q₀,qu⟩⟩ := mix
  have notEdge := neighbor_independent G sat.prop u p₀ q₀ (mem_inter.mp pu).1 (mem_inter.mp qu).1
  have small {x y} {J : Finset V} (yj : y ∈ J) (j4 : J.card = 4) (no : ¬G.Adj x y) :
      (mask G J x).card ≤ 3 := by
    have sub : mask G J x ⊆ J.erase y := fun v h =>
      mem_erase.mpr ⟨fun eq => no (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
    have h := card_le_card sub; simpa only [card_erase_of_mem yj,j4] using h
  have threeP {p q} (hp : p ∈ P) (hq : q ∈ Q) (no : ¬G.Adj p q) : (mask G T p).card = 3 := by
    have h := mt p; rw [noF (mem_sdiff.mp hp).1,card_empty,zero_add] at h
    have l := nearT p (mem_compl.mpr (mem_sdiff.mp hp).2)
    change 3 ≤ (mask G T p).card at l
    have b := small hq q4 no; omega
  have threeQ {p q} (hp : p ∈ P) (hq : q ∈ Q) (no : ¬G.Adj p q) : (mask G S q).card = 3 := by
    have h := ms q; rw [noFT (mem_sdiff.mp hq).1,card_empty,zero_add] at h
    have l := nearS q (mem_compl.mpr (mem_sdiff.mp hq).2)
    change 3 ≤ (mask G S q).card at l
    have b := small hp p4 (fun eq => no eq.symm); omega
  have pP := (mem_inter.mp pu).2; have qQ := (mem_inter.mp qu).2
  have unique (p) (hp : p ∈ P) (q) (hq : q ∈ Q) (no : ¬G.Adj p q) : p = p₀ ∧ q = q₀ := by
    constructor
    · by_contra ne
      exact indS p (mem_sdiff.mp hp).1 p₀ (mem_sdiff.mp pP).1
        (triT p (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hp).2,threeP hp hq no⟩)
          p₀ (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp pP).2,threeP pP qQ notEdge⟩) ne)
    · by_contra ne
      exact indT q (mem_sdiff.mp hq).1 q₀ (mem_sdiff.mp qQ).1
        (triS q (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hq).2,threeQ hp hq no⟩)
          q₀ (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp qQ).2,threeQ pP qQ notEdge⟩) ne)
  have z4 : z ≤ 4 := star_two G sat.prop F P Q U fiveF p₀ q₀ unique neigh triangle
  have small0 := small qQ q4 notEdge
  have others := sum_le_sum (s := P.erase p₀) (fun x _ => bound Q x)
  rw [sum_const,card_erase_of_mem pP,p4,q4,Nat.nsmul_eq_mul] at others
  have count := sum_erase_add (s := P) (fun x => (mask G Q x).card) pP
  change _ + _ = e at count
  clear * - z4 fail others count small0; omega

/-- Every triangle-free 22-vertex graph with 88 edges, maximum degree nine
and at most five degree-nine vertices admits a seventeen-deletion cut. -/
theorem one_to_five_nines_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (pos : 0 < (univ.filter (fun x => G.degree x = 9)).card)
    (few : (univ.filter (fun x => G.degree x = 9)).card ≤ 5) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  let A := univ.filter (fun x => G.degree x = 9)
  change A.card ≤ 5 at few
  by_cases small : A.card ≤ 4
  · exact one_to_four_nines_88 G ht order cap mass pos small
  have five : A.card = 5 := by omega
  by_cases sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G
  · exact five_saturated_88 G sat order cap mass five
  exact nonsaturated_few_88 G ht order cap mass few sat

/-- Ordered monochromatic edges after moving an independent set from the
complement of S onto S. The starting side S need not be independent. -/
private theorem shift_into (S T : Finset V) (dis : Disjoint S T) (it : Independent G T) :
    lossOn G univ (fun x => decide (x ∈ S ∪ T)) + 2*(∑ x ∈ T, G.degree x) =
      lossOn G univ (fun x => decide (x ∈ S)) + 4*∑ x ∈ T, (mask G S x).card := by
  classical
  let W := S ∪ T
  have sep : Disjoint T Wᶜ := disjoint_left.mpr fun x tx ox => mem_compl.mp ox (mem_union_right _ tx)
  have parts : T ∪ Wᶜ = Sᶜ := by
    ext x; by_cases sx : x ∈ S <;> by_cases tx : x ∈ T <;> simp_all [W,Finset.disjoint_left]
  have row (x : V) : (mask G Sᶜ x).card = (mask G T x).card + (mask G Wᶜ x).card :=
    parts ▸ mask_add G x _ _ sep
  have drow (x) (tx : x ∈ T) : G.degree x = (mask G S x).card + (mask G Wᶜ x).card := by
    have zero : mask G T x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ m =>
      it x tx _ (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have h := mask_add G x S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ x = G.neighborFinset x by simp [mask],G.card_neighborFinset_eq_degree,
      row,zero,card_empty,zero_add] at h
    exact h
  have d := sum_congr (s₁ := T) rfl drow
  rw [sum_add_distrib] at d
  have sr := sum_congr (s₁ := S) rfl (fun x _ => row x)
  rw [sum_add_distrib,internal_sum G S T] at sr
  have before := general_cut G S
  have after := general_cut G W
  simp only [sdiff_eq_inter_compl] at before after
  change _ + 2*(∑ x ∈ S, (mask G Sᶜ x).card) = _ at before
  change _ + 2*(∑ x ∈ W, (mask G Wᶜ x).card) = _ at after
  rw [show W = S ∪ T from rfl,sum_union dis] at after
  change lossOn G univ (fun x => decide (x ∈ W)) + 2*((∑ x ∈ S, (mask G Wᶜ x).card) +
    ∑ x ∈ T, (mask G Wᶜ x).card) = _ at after
  change lossOn G univ (fun x => decide (x ∈ W)) + _ = _
  clear * - d sr before after; omega

private theorem loss_compl_side (S : Finset V) :
    lossOn G univ (fun x => decide (x ∈ Sᶜ)) = lossOn G univ (fun x => decide (x ∈ S)) := by
  rw [loss_by_sides,loss_by_sides,compl_compl,add_comm]

/-- In a cut with at most 18 undirected errors, a single vertex which could
improve it would already attain the target of 17. -/
private theorem tight_single (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    {W : Finset V} (tight : lossOn G univ (fun x => decide (x ∈ W)) ≤ 36)
    {x} (ox : x ∉ W) : G.degree x ≤ 2*(mask G W x).card := by
  classical
  have dis : Disjoint W {x} := disjoint_left.mpr fun _ h one => ox (mem_singleton.mp one ▸ h)
  have ind : Independent G {x} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have eq := shift_into G W {x} dis ind
  simp only [sum_singleton] at eq
  have lower : 34 < lossOn G univ (fun v => decide (v ∈ W ∪ {x})) := by
    by_contra! yes; exact bad ⟨_,yes⟩
  omega

/-- Move the neighbors of u in M at no cost, then test u. In the new cut
its only opposite-side neighbors are in F. -/
private theorem switch_neighbors (ht : G.CliqueFree 3)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    (C F M : Finset V) (rem : Cᶜ = F ∪ M) (sep : Disjoint F M)
    (tight : lossOn G univ (fun x => decide (x ∈ C)) ≤ 36)
    (free : ∀ x ∈ M, 2*(mask G C x).card ≤ G.degree x) {u} (cu : u ∈ C) :
    G.degree u ≤ 2*(mask G F u).card := by
  classical
  let T := mask G M u
  have tm : T ⊆ M := inter_subset_right
  have mc : M ⊆ Cᶜ := rem ▸ subset_union_right
  have dis : Disjoint C T := disjoint_left.mpr fun _ c t => mem_compl.mp (mc (tm t)) c
  have ind : Independent G T := fun x hx y hy => neighbor_independent G ht u x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have h := shift_into G C T dis ind
  have cost := sum_le_sum (s := T) (fun x hx => free x (tm hx))
  rw [← mul_sum] at cost
  have newtight : lossOn G univ (fun x => decide (x ∈ (C ∪ T)ᶜ)) ≤ 36 := by
    rw [loss_compl_side]; clear * - h cost tight; omega
  have upper := tight_single G bad newtight (show u ∉ (C ∪ T)ᶜ from fun h => mem_compl.mp h (mem_union_left _ cu))
  have eq : mask G (C ∪ T)ᶜ u = mask G F u := by
    ext x; constructor
    · intro m
      obtain ⟨n,oc⟩ := mem_inter.mp m
      have cc : x ∈ Cᶜ := mem_compl.mpr fun c => mem_compl.mp oc (mem_union_left _ c)
      rw [rem] at cc
      exact mem_inter.mpr ⟨n,(mem_union.mp cc).resolve_right (fun mx => mem_compl.mp oc (mem_union_right _ (mem_inter.mpr ⟨n,mx⟩ : x ∈ T)))⟩
    · intro m
      obtain ⟨n,fx⟩ := mem_inter.mp m
      have cc : x ∈ Cᶜ := rem ▸ mem_union_left _ fx
      exact mem_inter.mpr ⟨n,mem_compl.mpr fun h => (mem_union.mp h).elim (mem_compl.mp cc) (fun t => disjoint_left.mp sep fx (tm t))⟩
  rwa [eq] at upper

private theorem four_internal (ht : G.CliqueFree 3) (U : Finset V) (four : U.card = 4) :
    (∑ x ∈ U, (mask G U x).card) ≤ 8 := by
  classical
  by_cases high : ∃ x ∈ U, 3 ≤ (mask G U x).card
  · obtain ⟨x,hx,deg⟩ := high
    have sub : mask G U x ⊆ U.erase x := fun _ h =>
      mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have size := card_erase_of_mem hx; rw [four] at size
    have eq := eq_of_subset_of_card_le sub (by omega)
    have row (y) (hy : y ∈ U.erase x) : (mask G U y).card ≤ 1 := by
      apply (card_le_card (t := {x}) ?_).trans (by simp)
      intro z hz; apply mem_singleton.mpr; by_contra ne
      have zy : z ∈ U.erase x := mem_erase.mpr ⟨ne,(mem_inter.mp hz).2⟩
      rw [← eq] at hy zy
      exact neighbor_independent G ht x y z (mem_inter.mp hy).1 (mem_inter.mp zy).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
    have r := sum_le_sum row; rw [sum_const,size,Nat.nsmul_eq_mul] at r
    have v := sum_erase_add (s := U) (fun y => (mask G U y).card) hx
    rw [eq,size] at v; omega
  · have r := sum_le_sum (s := U) (fun x hx => show (mask G U x).card ≤ 2 by
      by_contra! h; exact high ⟨x,hx,h⟩)
    simpa only [sum_const,four,Nat.nsmul_eq_mul] using r

/-- Accommodate possible edges inside K. The only internal edges on the
near side are in K, and on the far side they are all in M. -/
private theorem core_balance {A K F M : Finset V} (ia : Independent G A) (ak : Disjoint A K)
    (noAK : ∀ k ∈ K, ∀ a ∈ A, ¬ G.Adj k a)
    (rem : (A ∪ K)ᶜ = F ∪ M) (fm : Disjoint F M)
    (support : ∀ f ∈ F, G.neighborFinset f ⊆ A ∪ K) :
    let C := A ∪ K
    let z := ∑ x ∈ K, (mask G K x).card
    let r := ∑ x ∈ M, (mask G M x).card
    lossOn G univ (fun x => decide (x ∈ C)) = z+r ∧
      r + 2*(∑ x ∈ C, G.degree x) = 2*G.edgeFinset.card + z ∧
      ∀ m ∈ M, (mask G C m).card + (mask G M m).card = G.degree m := by
  classical
  intro C z r
  change Cᶜ = F ∪ M at rem
  have innerA {a} (ha : a ∈ A) : mask G C a = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    exact (mem_union.mp (mem_inter.mp hx).2).elim (fun ax => ia a ha x ax edge) (fun kx => noAK x kx a ha edge.symm)
  have innerK {k} (hk : k ∈ K) : mask G C k = mask G K k := by
    ext y; simp only [mask,C,mem_inter,mem_union,G.mem_neighborFinset]
    exact ⟨fun ⟨e,h⟩ => ⟨e,h.resolve_left (fun a => noAK k hk y a e)⟩,fun ⟨e,h⟩ => ⟨e,Or.inr h⟩⟩
  have innerF {f} (hf : f ∈ F) : mask G Cᶜ f = ∅ := eq_empty_iff_forall_notMem.mpr fun _ m =>
    mem_compl.mp (mem_inter.mp m).2 (support f hf (mem_inter.mp m).1)
  have innerM {m} (hm : m ∈ M) : mask G Cᶜ m = mask G M m := by
    have oc : m ∈ Cᶜ := rem ▸ mem_union_right _ hm
    ext y; simp only [mask,rem,mem_inter,mem_union]
    exact ⟨fun ⟨n,h⟩ => ⟨n,h.resolve_left (fun fy => mem_compl.mp oc
      (support y fy ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp n).symm)))⟩,
      fun ⟨n,my⟩ => ⟨n,Or.inr my⟩⟩
  have near : (∑ x ∈ C, (mask G C x).card) = z := by
    calc
      _ = (∑ x ∈ A, (mask G C x).card) + ∑ x ∈ K, (mask G C x).card := sum_union ak
      _ = z := by rw [sum_eq_zero (fun x hx => show (mask G C x).card = 0 by rw [innerA hx,card_empty]),
                      sum_congr rfl (fun x hx => congrArg Finset.card (innerK hx)),zero_add]
  have far : (∑ x ∈ Cᶜ, (mask G Cᶜ x).card) = r := by
    calc
      _ = (∑ x ∈ F, (mask G Cᶜ x).card) + ∑ x ∈ M, (mask G Cᶜ x).card := rem ▸ sum_union fm
      _ = r := by rw [sum_eq_zero (fun x hx => show (mask G Cᶜ x).card = 0 by rw [innerF hx,card_empty]),
                      sum_congr rfl (fun x hx => congrArg Finset.card (innerM hx)),zero_add]
  have loss := loss_by_sides G C; rw [near,far] at loss
  have split (x) : (mask G C x).card + (mask G Cᶜ x).card = G.degree x := by
    rw [← mask_add G x _ _ disjoint_compl_right,union_compl]; simp [mask]
  have count := sum_congr (s₁ := C) rfl (fun x _ => split x)
  rw [sum_add_distrib,near] at count
  have cut := general_cut G C
  simp only [sdiff_eq_inter_compl] at cut
  change _ + 2*(∑ x ∈ C, (mask G Cᶜ x).card) = _ at cut
  exact ⟨loss,by omega, fun m hm => innerM hm ▸ split m⟩

omit [Fintype V] in
private theorem tight_rows {M : Finset V} (f : V → ℕ) {n : ℕ} (cap : ∀ x ∈ M, f x ≤ n)
    (total : M.card*n ≤ ∑ x ∈ M, f x) : ∀ x ∈ M, f x = n := by
  classical
  intro x hx
  have s := sum_le_sum (s := M.erase x) (fun y hy => cap y (mem_erase.mp hy).2)
  rw [sum_const,Nat.nsmul_eq_mul] at s
  have c := card_erase_add_one hx
  have eq := congrArg (· * n) c; rw [add_mul,one_mul] at eq
  have a := sum_erase_add (s := M) f hx; have h := cap x hx; omega

/-- Three uncovered vertices force a cut with eighteen errors and an
eight-vertex low part with four internal neighbors per vertex. Its free
switches then improve that cut by at least one edge. -/
private theorem exclude_three_uncovered (ht : G.CliqueFree 3)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34)
    (A K F M : Finset V) (six : A.card = 6) (three : K.card = 3)
    (big : 5 ≤ F.card) (size : M.card + F.card = 13) (rem : (A ∪ K)ᶜ = F ∪ M)
    (ak : Disjoint A K) (fm : Disjoint F M)
    (low : ∀ x ∈ M, G.degree x ≤ 8)
    (intoA : ∀ f ∈ F, mask G A f = A)
    (support : ∀ f ∈ F, G.neighborFinset f ⊆ A ∪ K)
    (rows : ∀ x ∈ M, (mask G M x).card + F.card ≤ 9)
    (rSplit : ∀ x ∈ M, (mask G (A ∪ K) x).card + (mask G M x).card = G.degree x)
    (loss : lossOn G univ (fun x => decide (x ∈ A ∪ K)) =
      (∑ x ∈ K, (mask G K x).card) + ∑ x ∈ M, (mask G M x).card)
    (balance : (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) =
      68 + ∑ x ∈ K, (mask G K x).card)
    (degreeSum : (∑ x ∈ F, G.degree x) + (∑ x ∈ M, G.degree x) + (∑ x ∈ K, G.degree x) = 122) : False := by
  classical
  let C := A ∪ K
  let z := ∑ x ∈ K, (mask G K x).card
  let r := ∑ x ∈ M, (mask G M x).card
  let d := ∑ x ∈ K, G.degree x
  change lossOn G univ (fun x => decide (x ∈ C)) = z+r at loss
  change r+2*d = 68+z at balance
  have fail : 34 < z+r := by by_contra! yes; exact bad ⟨_,loss.le.trans yes⟩
  have z4 : z ≤ 4 := three_internal G ht K three
  have cap (x) (hx : x ∈ M) : (mask G M x).card ≤ 4 := by have h := rows x hx; omega
  have rcap := sum_le_sum cap
  rw [sum_const,Nat.nsmul_eq_mul] at rcap
  change r ≤ M.card*4 at rcap
  have force : M.card = 8 ∧ F.card = 5 ∧ r = 32 ∧ d = 20 ∧ z = 4 := by
    clear * - fail size big z4 rcap balance; omega
  obtain ⟨eight,five,r32,d20,zFour⟩ := force
  have tight : lossOn G univ (fun x => decide (x ∈ C)) ≤ 36 := by omega
  have inner := tight_rows (fun x => (mask G M x).card) cap (show M.card*4 ≤ r by rw [eight,r32])
  have reg (x) (hx : x ∈ M) : G.degree x = 8 := by
    have oc : x ∈ Cᶜ := rem ▸ mem_union_right _ hx
    have h := tight_single G bad tight (mem_compl.mp oc)
    have eq := rSplit x hx; rw [inner x hx] at eq
    change (mask G C x).card + 4 = G.degree x at eq
    have lo := low x hx; clear * - h eq lo; omega
  have free (x) (hx : x ∈ M) : 2*(mask G C x).card ≤ G.degree x := by
    have h := rSplit x hx; rw [reg x hx,inner x hx] at h
    change (mask G C x).card + 4 = 8 at h
    rw [reg x hx]; omega
  have localCut (k) (hk : k ∈ K) := switch_neighbors G ht bad C F M rem fm tight free (mem_union_right A hk)
  have upper := sum_le_sum localCut; rw [← mul_sum,internal_sum G K F] at upper
  change d ≤ _ at upper
  have frow (f) (hf : f ∈ F) : G.degree f = 6 + (mask G K f).card := by
    have h := mask_add G f A K ak
    rw [show mask G (A ∪ K) f = G.neighborFinset f from inter_eq_left.mpr (support f hf),
      G.card_neighborFinset_eq_degree,intoA f hf,six] at h
    exact h
  have fs := sum_congr (s₁ := F) rfl frow
  rw [sum_add_distrib,sum_const,five,Nat.nsmul_eq_mul] at fs
  rw [sum_congr rfl reg,sum_const,eight,Nat.nsmul_eq_mul] at degreeSum
  change _ + 8*8 + d = 122 at degreeSum
  clear * - upper fs degreeSum d20; omega

/-- For six highs at 88 edges at most two low vertices are uncovered in a
counterexample. Their number bounds the common core of all six neighborhoods.
With two uncovered lows that core has exactly four vertices. -/
theorem six_common_core_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card ≤ 2 ∧ 2 + K.card ≤ F.card ∧ F.card ≤ 3 + K.card ∧
    (K.card = 2 → F.card = 4) ∧
    (Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → K.card = 1 → F.card = 4 →
      (univ.image (fun x => G.neighborFinset x)).card ≤ 13) ∧
    (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 68 + ∑ x ∈ K, (mask G K x).card ∧
    ∀ x ∈ M, (mask G M x).card + F.card ≤ 9 := by
  classical
  intro A F K M
  let δ (x : V) := 8-G.degree x
  let B := A.biUnion fun a => G.neighborFinset a
  change A.card = 6 at six
  have da (x : V) : x ∈ A ↔ G.degree x = 9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have lo {x} (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have h := mt (da x).mpr (mem_compl.mp hx); have c := cap x; omega
  obtain ⟨_,budget,_,α⟩ := frontier_88 G ht order cap mass bad
  change (∑ x, δ x) = A.card at budget
  have apos : A.Nonempty := card_pos.mp (by omega)
  have haj := maximum_family G (fun a => G.neighborFinset a) A 9
    (fun a ha => (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha))
    (fun a _ => fun x hx y hy => neighbor_independent G ht a x y hx hy) α apos
  change 2*9 ≤ B.card + F.card at haj
  have bl : B ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  have fb : F ⊆ B := by
    obtain ⟨a,ha⟩ := apos
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have ucard := card_sdiff_of_subset bl
  change K.card = Aᶜ.card - B.card at ucard
  have lowcard : Aᶜ.card = 16 := by rw [card_compl,order,six]
  have cb := card_le_card bl
  have big : 2+K.card ≤ F.card := by omega
  have fl : F ⊆ Aᶜ := fb.trans bl
  have kl : K ⊆ Aᶜ := sdiff_subset
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) : ¬ G.Adj k a := fun e =>
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr e.symm⟩)
  have k3 : K.card ≤ 3 := by
    by_contra! many
    obtain ⟨U,uk,four⟩ := exists_subset_card_eq (show 4 ≤ K.card by omega)
    have check := high_side_balance G A U ia (uk.trans kl)
      (fun hu _ adj => mem_compl.mpr (fun ax => noAK _ (uk hu) _ ax ((G.mem_neighborFinset _ _).mp adj)))
      (fun a ha => (da a).mp ha) (fun u hu => lo (kl (uk hu))) bad
    change A.card*9 + U.card*8 + 18 ≤ G.edgeFinset.card + (∑ x ∈ U, (mask G U x).card) + ∑ x ∈ U, δ x at check
    have deficit := sum_le_univ_sum_of_nonneg (s := U) (f := δ) (fun _ => Nat.zero_le _)
    have inner := four_internal G ht U four
    clear * - check deficit budget six four mass inner; omega
  have dFK : Disjoint F K := disjoint_left.mpr fun _ f k => (mem_sdiff.mp k).2 (fb f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A ∪ K := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
      intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
      exact neighbor_independent G ht a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have ml : M ⊆ Aᶜ := sdiff_subset
  have mf {x} (hx : x ∈ M) : x ∉ F := fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
  have mk {x} (hx : x ∈ M) : x ∉ K := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
  have avoid {f v} (hf : f ∈ F) (hv : v ∈ M) : ¬ G.Adj f v := by
    intro e; have n := (G.mem_neighborFinset _ _).mpr e; have p := support f hf n
    exact (mem_union.mp p).elim (mem_compl.mp (ml hv)) (mk hv)
  have fi : Independent G F := by
    obtain ⟨a,ha⟩ := apos
    exact fun x hx y hy => neighbor_independent G ht a x y ((mem_filter.mp hx).2 a ha) ((mem_filter.mp hy).2 a ha)
  have localBound (v) (_ : v ∈ M) : (mask G M v).card + F.card ≤ 9 := by
    have ind : Independent G (mask G M v ∪ F) := by
      intro x hx y hy; rcases mem_union.mp hx with nx|fx <;> rcases mem_union.mp hy with ny|fy
      · exact neighbor_independent G ht v x y (mem_inter.mp nx).1 (mem_inter.mp ny).1
      · exact fun e => avoid fy (mem_inter.mp nx).2 e.symm
      · exact avoid fx (mem_inter.mp ny).2
      · exact fi x fx y fy
    have dis : Disjoint (mask G M v) F := disjoint_left.mpr fun _ m => mf (mem_inter.mp m).2
    simpa only [card_union_of_disjoint dis] using α _ ind
  let C := A ∪ K
  have ac : Disjoint A K := disjoint_left.mpr fun x ax kx => (mem_compl.mp (kl kx)) ax
  have ct : (∑ x ∈ C, G.degree x) = 54 + ∑ x ∈ K, G.degree x := by
    rw [show C = A ∪ K from rfl,sum_union ac,sum_congr rfl (fun x (hx : x ∈ A) => (da x).mp hx),sum_const,six,Nat.nsmul_eq_mul]
  have rem : Cᶜ = F ∪ M := by
    ext x
    by_cases fx : x ∈ F
    · have ax := mem_compl.mp (fl fx); have kx := disjoint_left.mp dFK fx; simp [C,fx,ax,kx]
    · simp [C,M,fx]
  have cm : Disjoint F M := disjoint_left.mpr fun _ f m => mf m f
  have intoA (f) (hf : f ∈ F) : mask G A f = A :=
    inter_eq_right.mpr fun a ha => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a ha)).symm
  have msize := card_sdiff_of_subset (union_subset fl kl)
  change M.card = Aᶜ.card - (F ∪ K).card at msize
  have used := card_le_card (union_subset fl kl)
  rw [card_union_of_disjoint dFK,lowcard] at used
  rw [card_union_of_disjoint dFK,lowcard] at msize
  obtain ⟨loss,balance,split⟩ := core_balance G ia ac noAK rem cm support
  rw [ct,mass] at balance
  let r := ∑ x ∈ M, (mask G M x).card
  let z := ∑ x ∈ K, (mask G K x).card
  let d := ∑ x ∈ K, G.degree x
  change r+2*(54+d) = 2*88+z at balance
  have bal : r+2*d = 68+z := by omega
  have dcap := sum_le_sum (s := K) (fun x hx => lo (kl hx))
  rw [sum_const,Nat.nsmul_eq_mul] at dcap; change d ≤ K.card*8 at dcap
  have k2 : K.card ≤ 2 := by
    by_contra! large
    have three : K.card = 3 := by omega
    have total := sum_add_sum_compl C (fun x => G.degree x)
    rw [G.sum_degrees_eq_twice_card_edges,mass,ct,rem,sum_union cm] at total
    apply exclude_three_uncovered G ht bad A K F M six three (by omega) (by omega)
      rem ac cm (fun _ hx => lo (ml hx)) intoA support localBound split loss bal
    omega
  have rcap (n : ℕ) (upper : ∀ x ∈ M, (mask G M x).card ≤ n) : r ≤ M.card*n := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum upper
  have limit : F.card ≤ 3 + K.card := by
    by_contra! large
    have cap' (x) (hx : x ∈ M) := localBound x hx
    rcases (show K.card = 0 ∨ K.card = 1 ∨ K.card = 2 by omega) with k|k|k
    · have b := rcap 5 (fun x hx => by have h := cap' x hx; omega)
      clear * - b bal dcap k large msize used; omega
    · have b := rcap 4 (fun x hx => by have h := cap' x hx; omega)
      clear * - b bal dcap k large msize used; omega
    · have b := rcap 3 (fun x hx => by have h := cap' x hx; omega)
      clear * - b bal dcap k large msize used; omega
  have fewTypes (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
      (k : K.card = 1) (f : F.card = 4) : (univ.image (fun x => G.neighborFinset x)).card ≤ 13 := by
    have ic : Independent G C := by
      intro x hx y hy; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
      · exact ia x ax y ay
      · exact fun e => noAK y ky x ax e.symm
      · exact noAK x kx y ay
      · have eq := card_le_one.mp k.le x kx y ky; rw [eq]; exact G.loopless.irrefl _
    have size : M.card = 11 := by omega
    have capI (I : Finset V) (sub : I ⊆ M) (ii : Independent G I) : I.card ≤ 5 := by
      have ind : Independent G (I ∪ F) := by
        intro x hx y hy; rcases mem_union.mp hx with ix|fx <;> rcases mem_union.mp hy with iy|fy
        · exact ii x ix y iy
        · exact fun e => avoid fy (sub ix) e.symm
        · exact avoid fx (sub iy)
        · exact fi x fx y fy
      have dis : Disjoint I F := (cm.mono_right sub).symm
      have h := α _ ind; rw [card_union_of_disjoint dis,f] at h; omega
    have lower : 52 ≤ r := by clear * - bal dcap k; omega
    have mTypes := eleven_dense_masks_ge G ht M size lower capI
    have all := independent_core_types G sat C F M ic rem support
    have cc : C.card = 7 := by change (A ∪ K).card = 7; rw [card_union_of_disjoint ac,six,k]
    clear * - all cc mTypes; omega
  refine ⟨k2,big,limit,?_,fewTypes,bal,localBound⟩
  intro k; by_contra ne
  have f : F.card = 5 := by omega
  have nine : M.card = 9 := by omega
  have four (x) (hx : x ∈ M) : (mask G M x).card ≤ 4 := by have h := localBound x hx; omega
  apply no_four_regular_nine G ht M nine
  apply tight_rows (fun x => (mask G M x).card) four
  change M.card*4 ≤ r; clear * - dcap k nine bal; omega

/-- In the H3 regime a saturated six-high graph either admits the desired cut
or has one of four pairs (uncovered low vertices, common neighbors of all highs). -/
theorem six_high_profiles_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    let k := (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card
    let f := (univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a).card
    (∃ c : V → Bool, lossOn G univ c ≤ 34) ∨
      ((k,f) = (0,2) ∨ (k,f) = (0,3) ∨ (k,f) = (1,3) ∨ (k,f) = (2,4)) := by
  classical
  intro A k f
  by_cases cut : ∃ c : V → Bool, lossOn G univ c ≤ 34
  · exact Or.inl cut
  obtain ⟨top,lower,upper,two,tiny,_,_⟩ := six_common_core_88 G sat.prop order cap mass six cut
  change k ≤ 2 at top
  change 2+k ≤ f at lower
  change f ≤ 3+k at upper
  change k = 2 → f = 4 at two
  have one : k = 1 → f ≠ 4 := fun hk hf => (by have t := tiny sat hk hf; omega)
  right; simp only [Prod.mk.injEq]; omega

/-- Three or more low vertices with no degree-nine neighbor suffice for a
seventeen-deletion cut, with no saturation or neighborhood-type assumption. -/
theorem six_uncovered_cut_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6) :
    let A := univ.filter (fun x => G.degree x = 9)
    3 ≤ (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card →
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro A three
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  have upper := (six_common_core_88 G ht order cap mass six bad).1
  change (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card ≤ 2 at upper
  omega

/-- In a six-high obstruction the three profiles attaining equality in the common-neighbor bound have equally frequent complementary high-neighbor sets. -/
theorem six_complementary_88 (ht : G.CliqueFree 3)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    F.card = K.card + 2 → ∀ P ⊆ A, (M.filter fun x => mask G A x = P).card = (M.filter fun x => mask G A x = A \ P).card := by
  classical
  intro A F K M tight
  change A.card = 6 at six
  let B := A.biUnion fun a => G.neighborFinset a
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  obtain ⟨_,_,_,α⟩ := frontier_88 G ht order cap mass bad
  have bl : B ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  have ac : Aᶜ.card = 16 := by rw [card_compl,order,six]
  have fb : F ⊆ B := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (by omega)
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => (mem_sdiff.mp k).2 (fb f)
  have u := card_sdiff_of_subset bl
  change K.card = Aᶜ.card - B.card at u
  have fl := union_subset (fb.trans bl) (show K ⊆ Aᶜ from sdiff_subset)
  have m := card_sdiff_of_subset fl
  change M.card = Aᶜ.card - (F ∪ K).card at m
  have ub := card_le_card bl
  have uf := card_le_card fl
  rw [card_union_of_disjoint fk] at m uf
  have top : B.card + F.card = 18 := by omega
  exact complementary_of_tight_core G ht A ia (fun a ha => (mem_filter.mp ha).2) α (by change M.card + 2*F.card = 18; omega) top

/-- With two uncovered lows, the ten remaining lows have exactly two complementary
pairs of high-neighbor sets in a maximal fourteen-type obstruction. The six
highs themselves then realize at most three open neighborhoods. -/
theorem six_two_uncovered_types_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card = 2 → ∀ a ∈ A,
      (M.image (fun x => orient A a (mask G A x))).card = 2 ∧
      (A.image (fun x => G.neighborFinset x)).card ≤ 3 := by
  classical
  intro A F K M two a aa
  let H := mask G A
  let C := M.image (fun x => orient A a (H x))
  let w (P : Finset V) := (M.filter (fun x => H x = P)).card
  let N := fun x => G.neighborFinset x
  let r := ∑ x ∈ M, (mask G M x).card
  let z := ∑ x ∈ K, (mask G K x).card
  let d := ∑ x ∈ K, G.degree x
  obtain ⟨_,_,_,ft,_,edges,_⟩ := six_common_core_88 G sat.prop order cap mass six bad
  have four : F.card = 4 := ft two
  change r+2*d = 68+z at edges
  change A.card = 6 at six
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have bl : A.biUnion N ⊆ Aᶜ := by
    intro x hx; obtain ⟨v,hv,xv⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia v hv x ax ((G.mem_neighborFinset _ _).mp xv)
  have fb : F ⊆ A.biUnion N := fun x hx => mem_biUnion.mpr ⟨a,aa,(mem_filter.mp hx).2 a aa⟩
  have fl := fb.trans bl
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => (mem_sdiff.mp k).2 (fb f)
  have ten := card_sdiff_of_subset (union_subset fl (show K ⊆ Aᶜ from sdiff_subset))
  change M.card = Aᶜ.card - (F ∪ K).card at ten
  rw [card_union_of_disjoint fk,card_compl,order,six,four,two] at ten
  have low (x) (kx : x ∈ K) : G.degree x ≤ 8 := by
    have na := mem_compl.mp (mem_sdiff.mp kx).1
    have ne : G.degree x ≠ 9 := fun h => na (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap x; omega
  have dc := sum_le_sum low
  rw [sum_const,Nat.nsmul_eq_mul,two] at dc
  change d ≤ 16 at dc
  have floor : 36 ≤ r := by omega
  have bal := six_complementary_88 G sat.prop order cap mass six bad (show F.card = K.card+2 by omega)
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  have sub (x) (_ : x ∈ M) : H x ⊆ A := inter_subset_right
  have cols := orient_properties M A H a aa sub non proper
  obtain ⟨sz,pos,real,limit⟩ := paired_capacity G sat.prop M A a aa non proper bal
  change M.card = 2 * (∑ P ∈ C, w P) at sz
  have total : (∑ P ∈ C, w P) = 5 := by omega
  change ∀ P ∈ C, 0 < w P at pos
  let capacity := ∑ P ∈ C, ∑ Q ∈ C, w P*w Q*block A P Q
  change r ≤ capacity at real
  change capacity ≤ (∑ P ∈ C, w P) * (∑ P ∈ C, w P) + ∑ P ∈ C, w P*w P at limit
  rw [total] at limit
  obtain ⟨maxC,heavy⟩ := weight_shape C w 5 total pos (Or.inr ⟨rfl,floor.trans (real.trans limit)⟩)
  have parts (x) : x ∈ A ∨ x ∈ F ∨ x ∈ K ∨ x ∈ M := by
    by_cases ax : x ∈ A; · exact Or.inl ax
    by_cases fx : x ∈ F; · exact Or.inr (Or.inl fx)
    by_cases kx : x ∈ K; · exact Or.inr (Or.inr (Or.inl kx))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr ax,fun h => (mem_union.mp h).elim fx kx⟩)))
  have full (x) (hx : x ∈ A) (f) (hf : f ∈ F) : G.Adj x f :=
    (G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 x hx)
  have void (x) (hx : x ∈ A) (k) (hk : k ∈ K) (adj : G.Adj x k) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset _ _).mpr adj⟩)
  let R := A.image (fun x => C.filter (fun P => x ∈ P))
  have hr := high_row_count G A F K M a parts ia full void
  change (A.image N).card ≤ R.card at hr
  have joint (ik : Independent G K) : Independent G (A ∪ K) := by
    intro x hx y hy e; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay e
    · exact void x ax y ky e
    · exact void y ay x kx e.symm
    · exact ik x kx y ky e
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A ∪ K := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro bx; obtain ⟨v,hv,xv⟩ := mem_biUnion.mp bx
    exact neighbor_independent G sat.prop v f x ((mem_filter.mp hf).2 v hv) xv ((G.mem_neighborFinset _ _).mp nx)
  have subR : R ⊆ C.powerset := by
    intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact mem_powerset.mpr (filter_subset _ _)
  have small : C.card ≤ 2 := by
    by_contra! many
    have three : C.card = 3 := by omega
    obtain ⟨P,hp,big,rest⟩ := heavy three
    have wp : w P = 3 := by omega
    have sq := sum_erase_add C (fun Q => w Q*w Q) hp
    have oth : (∑ Q ∈ C.erase P, w Q*w Q) = (C.erase P).card := by
      simp only [sum_congr rfl (fun Q (hQ : Q ∈ C.erase P) =>
        show w Q*w Q = 1 by rw [rest Q hQ]),sum_const,Nat.nsmul_eq_mul,mul_one]
    rw [oth,card_erase_of_mem hp,three,wp] at sq
    have exactCap : capacity = 36 := by omega
    have exactZ : z = 0 := by omega
    have exactR : r = 36 := by omega
    have trade := row_defect_trade A C a w P 3 0 cols three hp wp rest (by change 36+0 ≤ capacity; omega) (Or.inr rfl)
    change R.card + 0 ≤ 4 at trade
    have ik : Independent G K := by
      intro x hx y hy adj
      have nx := single_le_sum (s := K) (f := fun v => (mask G K v).card) (fun _ _ => Nat.zero_le _) hx
      have p := card_pos.mpr (show (mask G K x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,hy⟩⟩)
      change _ ≤ z at nx; omega
    have rem : (A ∪ K)ᶜ = F ∪ M := by
      ext x; by_cases fx : x ∈ F
      · have ax := mem_compl.mp (fl fx); have kx := disjoint_left.mp fk fx; simp [fx,ax,kx]
      · simp [M,fx]
    have graphTypes := independent_core_image_types G sat (A ∪ K) F M (joint ik) rem support
    let miss (x : V) := M.filter fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y
    have iden := paired_disjoint_count M A H a aa sub bal
    rw [counted_missing G sat.prop M A] at iden
    change r + (∑ x ∈ M, (miss x).card) = capacity at iden
    have noMissing (x) (hx : x ∈ M) : miss x = ∅ := by
      have l := single_le_sum (s := M) (f := fun y => (miss y).card) (fun _ _ => Nat.zero_le _) hx
      exact card_eq_zero.mp (by omega)
    let decode (P : Finset V) := M.filter fun y => Disjoint P (H y)
    have inside (x) (hx : x ∈ M) : mask G M x = decode (H x) := by
      ext y; constructor
      · intro h; obtain ⟨n,m⟩ := mem_inter.mp h
        exact mem_filter.mpr ⟨m,mask_disjoint G sat.prop A ((G.mem_neighborFinset _ _).mp n)⟩
      · intro h; obtain ⟨m,dis⟩ := mem_filter.mp h
        refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,m⟩
        by_contra no
        have e : y ∈ miss x := mem_filter.mpr ⟨m,dis,no⟩
        rw [noMissing x hx] at e
        exact notMem_empty _ e
    let pool := C ∪ C.image (fun P => A \ P)
    have imageSub : M.image (fun x => mask G M x) ⊆ pool.image decode := by
      intro T h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [inside x hx]; apply mem_image_of_mem
      have cx : orient A a (H x) ∈ C := mem_image_of_mem _ hx
      by_cases h : a ∈ H x
      · exact mem_union_left _ (by simpa [orient,h] using cx)
      · have c : A \ H x ∈ C := by simpa [orient,h] using cx
        exact mem_union_right _ (mem_image.mpr ⟨_,c,Finset.sdiff_sdiff_eq_self (sub x hx)⟩)
    have mTypes := (card_le_card imageSub).trans card_image_le
    have p1 := card_union_le C (C.image (fun P => A \ P))
    have p2 : (C.image (fun P => A \ P)).card ≤ C.card := card_image_le
    change pool.card ≤ _ at p1
    change (univ.image N).card ≤ ((A ∪ K).image N).card + 1 + _ at graphTypes
    rw [image_union] at graphTypes
    have ck := card_union_le (A.image N) (K.image N)
    have kt : (K.image N).card ≤ K.card := card_image_le
    change 14 ≤ (univ.image N).card at types
    omega
  have pairCount : C.card = 2 := by
    by_contra nope
    have one : C.card ≤ 1 := by omega
    have up := card_le_card subR
    rw [card_powerset] at up
    have highTypes : (A.image N).card ≤ 2 := by
      rcases (show C.card = 0 ∨ C.card = 1 by omega) with h|h <;> rw [h] at up <;> omega
    have out (f) (hf : f ∈ F) (x) (hx : x ∈ M) (e : G.Adj f x) : False := by
      rcases mem_union.mp (support f hf ((G.mem_neighborFinset _ _).mpr e)) with ax|kx
      · exact mem_compl.mp (mem_sdiff.mp hx).1 ax
      · exact (mem_sdiff.mp hx).2 (mem_union_right _ kx)
    have kt : (K.image N).card ≤ K.card := card_image_le
    have unionAll : A ∪ F ∪ K ∪ M = univ := eq_univ_of_forall fun x => by
      rcases parts x with h|h|h|h <;> simp [h]
    have combined : (univ.image N).card ≤
        (A.image N).card + (F.image N).card + (K.image N).card + (M.image N).card := by
      conv_lhs => rw [← unionAll,image_union,image_union,image_union]
      have t1 := card_union_le (A.image N) (F.image N)
      have t2 := card_union_le (A.image N ∪ F.image N) (K.image N)
      have t3 := card_union_le (A.image N ∪ F.image N ∪ K.image N) (M.image N)
      omega
    change 14 ≤ (univ.image N).card at types
    by_cases ik : Independent G K
    · have fpool : F.image N ⊆ {A ∪ K} := by
        intro T h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        refine mem_singleton.mpr (complete_to_independent G sat (joint ik) ?_ (support f hf))
        intro u; exact (mem_union.mp u).elim (mem_compl.mp (fl hf)) (disjoint_left.mp fk hf)
      have ft := card_le_card fpool
      rw [card_singleton] at ft
      have mt := few_low_types G sat A F K M a parts out non small
      change (M.image N).card ≤ 2*C.card*2^K.card at mt
      rw [two] at mt
      omega
    · let U := K.powerset.erase K
      have allowed (x : V) : mask G K x ∈ U := by
        refine mem_erase.mpr ⟨?_,mem_powerset.mpr inter_subset_right⟩
        intro eq; apply ik
        intro s hs t ht
        rw [← eq] at hs ht
        exact neighbor_independent G sat.prop x s t (mem_inter.mp hs).1 (mem_inter.mp ht).1
      have uc : U.card = 3 := by
        dsimp [U]; rw [card_erase_of_mem (mem_powerset.mpr Subset.rfl),card_powerset,two]
        decide
      have mt := low_types_from_masks G sat A F K M a parts out non small U (fun x _ => allowed x)
      change (M.image N).card ≤ 2*C.card*U.card at mt
      rw [uc] at mt
      have fpool : F.image N ⊆ U.image (fun S => A ∪ S) := by
        intro T h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        refine mem_image.mpr ⟨mask G K f,allowed f,?_⟩
        apply Subset.antisymm
        · intro x hx; rcases mem_union.mp hx with ax|kx
          · exact (G.mem_neighborFinset _ _).mpr (full x ax f hf).symm
          · exact (mem_inter.mp kx).1
        · intro x hx; rcases mem_union.mp (support f hf hx) with ax|kx
          · exact mem_union_left _ ax
          · exact mem_union_right _ (mem_inter.mpr ⟨hx,kx⟩)
      have ft := (card_le_card fpool).trans card_image_le
      omega
  refine ⟨pairCount,?_⟩
  change (A.image N).card ≤ 3
  by_contra! many
  have up := card_le_card subR
  rw [card_powerset] at up
  have pair : C.card = 2 := by
    by_contra h; have cases : C.card = 0 ∨ C.card = 1 := by omega
    rcases cases with h|h <;> rw [h] at up <;> omega
  have allRows := eq_of_subset_of_card_le subR (by rw [card_powerset,pair]; omega)
  have ceiling := two_column_capacity A C w a cols pair allRows total pos
  change capacity ≤ 34 at ceiling
  omega

/-- Four distinct neighborhoods among the six degree-nine vertices suffice
for a seventeen-deletion cut when exactly two low vertices have no high
neighbor in a maximal 88-edge graph with fourteen neighborhood types. -/
theorem six_four_high_types_cut_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card = 2 →
    4 ≤ (A.image (fun x => G.neighborFinset x)).card →
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro A two four
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  change A.card = 6 at six
  obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (by omega)
  have h := (six_two_uncovered_types_88 G sat order cap mass six types bad two a ha).2
  change (A.image (fun x => G.neighborFinset x)).card ≤ 3 at h
  omega

/-- One side of the split of A defined by P. -/
private noncomputable def splitSide (A P : Finset V) (b : Bool) : Finset V :=
  if b then P else A \ P

omit [Fintype V] in
private theorem split_flip (A P : Finset V) (sub : P ⊆ A) (b : Bool) :
    A \ splitSide A P b = splitSide A P (!b) := by
  cases b <;> simp [splitSide,Finset.sdiff_sdiff_eq_self sub]

private theorem split_mem (A : Finset V) (x v : V) (hv : v ∈ A) (b : Bool) :
    v ∈ splitSide A (mask G A x) b ↔ decide (x ∈ G.neighborFinset v) = b := by
  cases b <;> simp [splitSide,mask,hv,G.adj_comm x v]

/-- Some choice of a side from each of two splits is disjoint when the
vertices in A realize at most three full open neighborhoods. -/
private theorem missing_split_cell (A : Finset V) (x y : V)
    (few : (A.image (fun v => G.neighborFinset v)).card ≤ 3) :
    ∃ b c, Disjoint (splitSide A (mask G A x) b) (splitSide A (mask G A y) c) := by
  classical
  let code (T : Finset V) := (decide (x ∈ T),decide (y ∈ T))
  let I := (A.image (fun v => G.neighborFinset v)).image code
  have lim : I.card ≤ 3 := card_image_le.trans few
  have omitted : ∃ p : Bool × Bool, p ∉ I := by
    by_contra! h
    have e : I = univ := eq_univ_of_forall h
    have h4 : I.card = 4 := by rw [e,card_univ]; decide
    omega
  obtain ⟨⟨b,c⟩,out⟩ := omitted
  refine ⟨b,c,disjoint_left.mpr ?_⟩
  intro v hb hc
  have hv : v ∈ A := by cases b <;> simp only [splitSide,Bool.false_eq_true,if_false,if_true] at hb <;>
                           first | exact (mem_sdiff.mp hb).1 | exact (mem_inter.mp hb).2
  have eq : code (G.neighborFinset v) = (b,c) :=
    Prod.ext ((split_mem G A x v hv b).mp hb) ((split_mem G A y v hv c).mp hc)
  exact out (eq ▸ mem_image_of_mem code (mem_image_of_mem _ hv))

omit [Fintype V] in
private theorem distinct_sides (A P Q : Finset V) (p : P ⊆ A) (q : Q ⊆ A)
    (diff : P ≠ Q) (opp : P ≠ A \ Q) (b c : Bool) : splitSide A P b ≠ splitSide A Q c := by
  cases b <;> cases c <;> simp only [splitSide,Bool.false_eq_true,if_false,if_true]
  · intro e
    apply diff
    simpa only [Finset.sdiff_sdiff_eq_self p,Finset.sdiff_sdiff_eq_self q] using congrArg (fun T => A \ T) e
  · intro e; exact opp (by simpa only [Finset.sdiff_sdiff_eq_self p] using congrArg (fun T => A \ T) e)
  · exact opp
  · exact diff

omit [Fintype V] in
private theorem both_sides (A P : Finset V) (p : P ⊆ A) (b : Bool) :
    splitSide A P b ⊆ A ∧ ∀ T, T = P ∨ T = A \ P →
      T = splitSide A P b ∨ T = A \ splitSide A P b := by
  cases b <;> simp [splitSide,Finset.sdiff_sdiff_eq_self p,p,sdiff_subset,or_comm]

/-- The two-uncovered obstruction has three nonempty high classes. Two of
them, P and Q, are disjoint and determine every high-neighbor set in M.
The four residual class sizes, in complementary pairs, are w,w,5-w,5-w
where w is one or two. Within M the two masks determine adjacency exactly. -/
theorem six_two_uncovered_partition_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    let H := mask G A
    let w (P : Finset V) := (M.filter (fun x => H x = P)).card
    K.card = 2 →
    (A.image (fun x => G.neighborFinset x)).card = 3 ∧
    (∀ x ∈ M, ∀ y ∈ M, G.Adj x y ↔ Disjoint (H x) (H y) ∧ Disjoint (mask G K x) (mask G K y)) ∧
    ∃ P Q : Finset V, P ⊆ A ∧ Q ⊆ A ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      (A \ (P ∪ Q)).Nonempty ∧ (w P = 1 ∨ w P = 2) ∧ w P + w Q = 5 ∧
      w P = w (A \ P) ∧ w Q = w (A \ Q) ∧
      ∀ x ∈ M, (H x = P ∨ H x = A \ P) ∨ (H x = Q ∨ H x = A \ Q) := by
  classical
  intro A F K M H w two
  change A.card = 6 at six
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (by omega)
  let C := M.image (fun x => orient A a (H x))
  let N := fun x => G.neighborFinset x
  have ⟨cc,high⟩ := six_two_uncovered_types_88 G sat order cap mass six types bad two a aa
  change C.card = 2 at cc
  change (A.image N).card ≤ 3 at high
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have bl : A.biUnion N ⊆ Aᶜ := by
    intro x hx; obtain ⟨v,hv,xv⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia v hv x ax ((G.mem_neighborFinset _ _).mp xv)
  have fb : F ⊆ A.biUnion N := fun x hx => mem_biUnion.mpr ⟨a,aa,(mem_filter.mp hx).2 a aa⟩
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => (mem_sdiff.mp k).2 (fb f)
  have four : F.card = 4 := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.1 two
  have ten := card_sdiff_of_subset (union_subset (fb.trans bl) (show K ⊆ Aᶜ from sdiff_subset))
  change M.card = Aᶜ.card - (F ∪ K).card at ten
  rw [card_union_of_disjoint fk,card_compl,order,six,four,two] at ten
  have bal := six_complementary_88 G sat.prop order cap mass six bad (show F.card = K.card+2 by omega)
  change ∀ P ⊆ A, w P = w (A \ P) at bal
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  obtain ⟨size,pos,_,_⟩ := paired_capacity G sat.prop M A a aa non proper bal
  change M.card = 2 * (∑ P ∈ C, w P) at size
  change ∀ P ∈ C, 0 < w P at pos
  have cols := orient_properties M A H a aa (fun _ _ => inter_subset_right) non proper
  obtain ⟨B,D,ne,ce⟩ := card_eq_two.mp cc
  have sorted : ∃ P Q, P ≠ Q ∧ C = {P,Q} ∧ w P ≤ w Q := by
    by_cases h : w B ≤ w D
    · exact ⟨B,D,ne,ce,h⟩
    · exact ⟨D,B,ne.symm,ce.trans (Finset.pair_comm _ _),by omega⟩
  obtain ⟨P,Q,pq,eC,le⟩ := sorted
  have hp : P ∈ C := by simp [eC]
  have hq : Q ∈ C := by simp [eC]
  obtain ⟨ap,pa,pp⟩ := cols P hp
  obtain ⟨aq,qa,qp⟩ := cols Q hq
  have opp : P ≠ A \ Q := fun e => (mem_sdiff.mp (e ▸ ap)).2 aq
  have pp0 := pos P hp
  have qq0 := pos Q hq
  rw [eC,sum_pair pq] at size
  have tot : w P + w Q = 5 := by omega
  obtain ⟨x,mx⟩ := card_pos.mp pp0
  obtain ⟨y,my⟩ := card_pos.mp qq0
  have px' : mask G A x = P := (mem_filter.mp mx).2
  have qy' : mask G A y = Q := (mem_filter.mp my).2
  obtain ⟨b,c,ds⟩ := missing_split_cell G A x y high
  rw [px',qy'] at ds
  let S := splitSide A P b
  let T := splitSide A Q c
  change Disjoint S T at ds
  have pside := both_sides A P pa b
  have qside := both_sides A Q qa c
  have sa : S ⊆ A := pside.1
  have ta : T ⊆ A := qside.1
  have sideNon (Z : Finset V) (aZ : a ∈ Z) (za : Z ⊆ A) (prop : Z ≠ A) (k : Bool) :
      (splitSide A Z k).Nonempty := by
    cases k
    · change (A \ Z).Nonempty
      obtain ⟨v,av,vz⟩ := not_subset.mp (show ¬ A ⊆ Z from fun az => prop (Subset.antisymm za az))
      exact ⟨v,mem_sdiff.mpr ⟨av,vz⟩⟩
    · exact ⟨a,aZ⟩
  have sn : S.Nonempty := sideNon P ap pa pp b
  have tn : T.Nonempty := sideNon Q aq qa qp c
  have rn : (A \ (S ∪ T)).Nonempty := by
    by_contra! empty
    have eq : S = A \ T := by
      ext v; constructor
      · intro sv; exact mem_sdiff.mpr ⟨sa sv,disjoint_left.mp ds sv⟩
      · intro h; have av := (mem_sdiff.mp h).1; have nt := (mem_sdiff.mp h).2
        by_contra ns
        have hv : v ∈ A \ (S ∪ T) := mem_sdiff.mpr ⟨av,fun mem => (mem_union.mp mem).elim ns nt⟩
        exact (show (A \ (S ∪ T)).Nonempty from ⟨v,hv⟩).ne_empty empty
    change splitSide A P b = A \ splitSide A Q c at eq
    rw [split_flip A Q qa] at eq
    exact distinct_sides A P Q pa qa pq opp b (!c) eq
  have distinguish (v u : V) (hv : v ∈ A) (hu : u ∈ A) (nv : N v = N u) (j : V) (k : Bool) :
      v ∈ splitSide A (mask G A j) k ↔ u ∈ splitSide A (mask G A j) k := by
    rw [split_mem G A j v hv k,split_mem G A j u hu k]
    change (decide (j ∈ N v) = k) ↔ (decide (j ∈ N u) = k); rw [nv]
  have high3 : (A.image N).card = 3 := by
    obtain ⟨s,hs⟩ := sn; obtain ⟨t,ht⟩ := tn; obtain ⟨r,rr⟩ := rn
    obtain ⟨ar,ro⟩ := mem_sdiff.mp rr
    have difS {v u : V} (hv : v ∈ S) (hu : u ∈ A) (nu : u ∉ S) : N v ≠ N u := by
      intro eq; have h := distinguish v u (sa hv) hu eq x b
      rw [px'] at h; exact nu (h.mp hv)
    have difT {u : V} (hu : u ∈ A) (nu : u ∉ T) : N t ≠ N u := by
      intro eq; have h := distinguish t u (ta ht) hu eq y c
      rw [qy'] at h; exact nu (h.mp ht)
    have lb : 2 < (A.image N).card := two_lt_card_iff.mpr
      ⟨N s,N t,N r,mem_image_of_mem _ (sa hs),mem_image_of_mem _ (ta ht),mem_image_of_mem _ ar,
        difS hs (ta ht) (disjoint_left.mp ds.symm ht),difS hs ar (fun h => ro (mem_union_left _ h)),
        difT ar (fun h => ro (mem_union_right _ h))⟩
    omega
  have parts (v) : v ∈ A ∨ v ∈ F ∨ v ∈ K ∨ v ∈ M := by
    by_cases av : v ∈ A; · exact Or.inl av
    by_cases fv : v ∈ F; · exact Or.inr (Or.inl fv)
    by_cases kv : v ∈ K; · exact Or.inr (Or.inr (Or.inl kv))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr av,fun h => (mem_union.mp h).elim fv kv⟩)))
  have out (f) (hf : f ∈ F) (v) (hv : v ∈ M) (adj : G.Adj f v) : False := by
    have vk : v ∉ K := fun k => (mem_sdiff.mp hv).2 (mem_union_right _ k)
    have vb : v ∈ A.biUnion N := by
      by_contra notv; exact vk (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,notv⟩)
    obtain ⟨j,hj,vj⟩ := mem_biUnion.mp vb
    exact neighbor_independent G sat.prop j f v ((mem_filter.mp hf).2 j hj) vj adj
  refine ⟨high3,residual_adjacency_from_masks G sat A F K M a parts out non cc.le, S,T,sa,ta,ds,sn,tn,rn,?_⟩
  have wt (Z) (za : Z ⊆ A) (k : Bool) : w (splitSide A Z k) = w Z := by
    cases k <;> first | exact (bal Z za).symm | rfl
  have ws : w S = w P := wt P pa b
  have wT : w T = w Q := wt Q qa c
  refine ⟨by omega,by omega,bal S sa,bal T ta,?_⟩
  intro v mv
  have enc := mem_image_of_mem (fun v => orient A a (H v)) mv
  change orient A a (H v) ∈ C at enc
  rw [eC,mem_insert,mem_singleton] at enc
  have entry {Z : Finset V} (he : orient A a (H v) = Z) : H v = Z ∨ H v = A \ Z := by
    by_cases h : a ∈ H v
    · exact Or.inl (by simpa [orient,h] using he)
    · right; have eq : A \ H v = Z := by simpa [orient,h] using he
      rw [← eq,Finset.sdiff_sdiff_eq_self (show H v ⊆ A from inter_subset_right)]
  exact enc.elim (fun h => Or.inl (pside.2 _ (entry h))) (fun h => Or.inr (qside.2 _ (entry h)))

/-- The four residual classes are ordered along a path: the high masks
A minus P, P, Q and A minus Q label successive classes. A residual edge
can only join successive classes. -/
noncomputable def highMaskOnPath (A P Q : Finset V) : Fin 4 → Finset V :=
  ![A \ P, P, Q, A \ Q]

omit [Fintype V] in
private theorem path_disjoint (A P Q : Finset V) (pa : P ⊆ A) (qa : Q ⊆ A)
    (ds : Disjoint P Q) (pn : P.Nonempty) (qn : Q.Nonempty) (rn : (A \ (P ∪ Q)).Nonempty)
    (i j : Fin 4) :
    Disjoint (highMaskOnPath A P Q i) (highMaskOnPath A P Q j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  classical
  obtain ⟨p,hp⟩ := pn; obtain ⟨q,hq⟩ := qn; obtain ⟨r,hr⟩ := rn
  have pQ : p ∈ A \ Q := mem_sdiff.mpr ⟨pa hp,disjoint_left.mp ds hp⟩
  have qP : q ∈ A \ P := mem_sdiff.mpr ⟨qa hq,disjoint_left.mp ds.symm hq⟩
  have rP : r ∈ A \ P := mem_sdiff.mpr ⟨(mem_sdiff.mp hr).1,fun h => (mem_sdiff.mp hr).2 (mem_union_left _ h)⟩
  have rQ : r ∈ A \ Q := mem_sdiff.mpr ⟨(mem_sdiff.mp hr).1,fun h => (mem_sdiff.mp hr).2 (mem_union_right _ h)⟩
  have no {B D : Finset V} {x : V} (bx : x ∈ B) (dx : x ∈ D) : ¬ Disjoint B D := fun h => disjoint_left.mp h bx dx
  have pD : Disjoint P (A \ P) := disjoint_left.mpr fun _ px k => (mem_sdiff.mp k).2 px
  have qD : Disjoint Q (A \ Q) := disjoint_left.mpr fun _ qx k => (mem_sdiff.mp k).2 qx
  fin_cases i <;> fin_cases j <;> simp [highMaskOnPath,pD,pD.symm,qD,qD.symm,ds,ds.symm,
    no hp pQ,no pQ hp,no qP hq,no hq qP,no rP rQ,no rQ rP,
    (show P.Nonempty from ⟨p,hp⟩).ne_empty,(show Q.Nonempty from ⟨q,hq⟩).ne_empty,(show (A \ P).Nonempty from ⟨q,qP⟩).ne_empty,
    (show (A \ Q).Nonempty from ⟨p,pQ⟩).ne_empty]

/-- In the two-uncovered obstruction the residual graph is a subgraph of a
four-class path with successive class sizes w,w,5-w,5-w. The two uncovered
vertices specify exactly which edges between successive classes are absent.
Every common neighbor of the six highs sees both uncovered vertices if they
are independent, and exactly one if they are adjacent. -/
theorem six_two_uncovered_path_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card = 2 →
    ∃ u v : V, u ≠ v ∧ K = {u,v} ∧
      (∀ f ∈ F, if G.Adj u v then G.neighborFinset f = insert u A ∨ G.neighborFinset f = insert v A
        else G.neighborFinset f = A ∪ K) ∧
    ∃ P Q : Finset V, P ⊆ A ∧ Q ⊆ A ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧ (A \ (P ∪ Q)).Nonempty ∧
    ∃ (tag : V → Fin 4) (k : ℕ), (k = 1 ∨ k = 2) ∧
      (∀ x ∈ M, mask G A x = highMaskOnPath A P Q (tag x)) ∧
      (∀ i, (M.filter (fun x => tag x = i)).card = if i.val ≤ 1 then k else 5-k) ∧
      (∀ x ∈ M, ∀ y ∈ M, G.Adj x y ↔
        ((tag x).val+1 = (tag y).val ∨ (tag y).val+1 = (tag x).val) ∧
        ¬ (G.Adj x u ∧ G.Adj y u) ∧ ¬ (G.Adj x v ∧ G.Adj y v)) := by
  classical
  intro A F K M two
  obtain ⟨u,v,uv,ke⟩ := card_eq_two.mp two
  have uk : u ∈ K := by simp [ke]
  have vk : v ∈ K := by simp [ke]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have noAK (a) (ha : a ∈ A) (z) (hz : z ∈ K) (e : G.Adj a z) : False :=
    (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr e⟩)
  have core (f) (hf : f ∈ F) : A ⊆ G.neighborFinset f := fun a ha =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a ha)).symm
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A ∪ K := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro b; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp b
    exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have out (f) (hf : f ∈ F) : f ∉ A ∪ K := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 6 at six; omega)
    have fa := (mem_filter.mp hf).2 a ha
    intro h; rcases mem_union.mp h with af|kf
    · exact ia a ha f af ((G.mem_neighborFinset _ _).mp fa)
    · exact (mem_sdiff.mp kf).2 (mem_biUnion.mpr ⟨a,ha,fa⟩)
  refine ⟨u,v,uv,ke,?_,?_⟩
  · intro f hf
    split_ifs with e
    · have hit : u ∈ G.neighborFinset f ∨ v ∈ G.neighborFinset f := by
        by_contra! neither
        have sub : G.neighborFinset f ⊆ A := by
          intro x nx; rcases mem_union.mp (support f hf nx) with ax|kx
          · exact ax
          · rw [ke,mem_insert,mem_singleton] at kx; rcases kx with rfl|rfl <;> tauto
        have fu : f ≠ u := fun eq => out f hf (mem_union_right _ (eq ▸ uk))
        obtain ⟨s,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat fu
          (fun adj => neither.1 ((G.mem_neighborFinset _ _).mpr adj))
        have one : s.card = 1 := by have h := cx.2; rw [card_insert_of_notMem ix] at h; omega
        obtain ⟨z,rfl⟩ := card_eq_one.mp one
        have fz : G.Adj f z := cx.1 (by simp) (by simp) (by simpa using ix)
        have uz : G.Adj u z := cy.1 (by simp) (by simp) (by simpa using iy)
        exact noAK z (sub ((G.mem_neighborFinset _ _).mpr fz)) u uk uz.symm
      have only {s t : V} (pair : K = {s,t}) (adj : G.Adj s t) (ns : s ∈ G.neighborFinset f) :
          G.neighborFinset f = insert s A := by
        apply Subset.antisymm
        · intro x nx; rcases mem_union.mp (support f hf nx) with ax|kx
          · exact mem_insert_of_mem ax
          · rw [pair,mem_insert,mem_singleton] at kx; rcases kx with rfl|rfl
            · exact mem_insert_self _ _
            · exact (neighbor_independent G sat.prop f s _ ns nx adj).elim
        · exact insert_subset ns (core f hf)
      exact hit.elim (fun h => Or.inl (only ke e h)) (fun h => Or.inr (only (ke.trans (Finset.pair_comm _ _)) e.symm h))
    · have ik : Independent G K := by
        intro x hx y hy; rw [ke,mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact e | exact fun h => e h.symm
      have joint : Independent G (A ∪ K) := by
        intro x hx y hy h; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
        · exact ia x ax y ay h
        · exact noAK x ax y ky h
        · exact noAK y ay x kx h.symm
        · exact ik x kx y ky h
      exact complete_to_independent G sat joint (out f hf) (support f hf)
  · obtain ⟨_,adj,P,Q,pa,qa,ds,pn,qn,rn,k,tot,wp,wq,all⟩ :=
      six_two_uncovered_partition_88 G sat order cap mass six types bad two
    let H := mask G A
    let w (T : Finset V) := (M.filter fun x => H x = T).card
    change w P = 1 ∨ w P = 2 at k
    change w P + w Q = 5 at tot
    change w P = w (A \ P) at wp
    change w Q = w (A \ Q) at wq
    have label (x) (hx : x ∈ M) : ∃ i, H x = highMaskOnPath A P Q i := by
      rcases all x hx with (h|h)|(h|h)
      · exact ⟨1,h⟩
      · exact ⟨0,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    let tag (x : V) : Fin 4 := if hx : x ∈ M then (label x hx).choose else 0
    have realize (x) (hx : x ∈ M) : H x = highMaskOnPath A P Q (tag x) := by
      simpa [tag,hx] using (label x hx).choose_spec
    have inj : Function.Injective (highMaskOnPath A P Q) := by
      have sig (i j : Fin 4) (e : highMaskOnPath A P Q i = highMaskOnPath A P Q j) (t : Fin 4) :
          (i.val+1 = t.val ∨ t.val+1 = i.val) ↔ (j.val+1 = t.val ∨ t.val+1 = j.val) := by
        rw [← path_disjoint A P Q pa qa ds pn qn rn i t,← path_disjoint A P Q pa qa ds pn qn rn j t,e]
      have unique : ∀ i j : Fin 4,
          (∀ t : Fin 4, (i.val+1=t.val ∨ t.val+1=i.val) ↔ (j.val+1=t.val ∨ t.val+1=j.val)) → i=j := by decide
      exact fun i j e => unique i j (sig i j e)
    refine ⟨P,Q,pa,qa,ds,pn,qn,rn,tag,w P,k,realize,?_,?_⟩
    · intro i
      have sets : M.filter (fun x => tag x = i) = M.filter (fun x => H x = highMaskOnPath A P Q i) := by
        ext x; simp only [mem_filter]; apply and_congr_right; intro hx
        rw [realize x hx,inj.eq_iff]
      rw [sets]
      change w (highMaskOnPath A P Q i) = _
      fin_cases i <;> simp [highMaskOnPath] <;> omega
    · intro x hx y hy
      rw [adj x hx y hy]
      change (Disjoint (H x) (H y) ∧ _) ↔ _
      rw [realize x hx,realize y hy,path_disjoint A P Q pa qa ds pn qn rn]
      apply and_congr_right; intro _
      change Disjoint (mask G K x) (mask G K y) ↔ _
      simp only [Finset.disjoint_left,mask,mem_inter,ke,mem_insert,mem_singleton,G.mem_neighborFinset]
      constructor
      · intro h; exact ⟨fun k => h (a := u) ⟨k.1,Or.inl rfl⟩ ⟨k.2,Or.inl rfl⟩,
          fun k => h (a := v) ⟨k.1,Or.inr rfl⟩ ⟨k.2,Or.inr rfl⟩⟩
      · rintro ⟨nu,nv⟩ z ⟨xz,zu|zv⟩ ⟨yz,_⟩
        · exact nu ⟨zu ▸ xz,zu ▸ yz⟩
        · exact nv ⟨zv ▸ xz,zv ▸ yz⟩

/-- For a four-class path, removing class 2 leaves only edges between the
two classes of size k. The sum of the remaining degrees is at most 2k². -/
private theorem residual_path_switch {M : Finset V} (tag : V → Fin 4) (k : ℕ)
    (sizes : ∀ i, (M.filter (fun x => tag x = i)).card = if i.val ≤ 1 then k else 5-k)
    (edges : ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → (tag x).val+1 = (tag y).val ∨ (tag y).val+1 = (tag x).val) :
    let T := M.filter fun x => tag x = 2
    T.card = 5-k ∧ Independent G T ∧
      (∑ x ∈ M, (mask G M x).card) ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k := by
  classical
  intro T
  let B (i : Fin 4) := M.filter fun x => tag x = i
  let U := M \ T
  let J := B 0 ∪ B 1
  have tm : T ⊆ M := filter_subset _ _
  have um : U ⊆ M := sdiff_subset
  have it : Independent G T := by
    intro x hx y hy e
    have h := edges x (tm hx) y (tm hy) e
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at h
    omega
  refine ⟨by simpa only [show (2 : Fin 4).val ≤ 1 ↔ False by decide,if_false] using sizes 2,it,?_⟩
  have b0 : (B 0).card = k := by simpa [B] using sizes 0
  have b1 : (B 1).card = k := by simpa [B] using sizes 1
  have cj : J.card ≤ 2*k := by have h := card_union_le (B 0) (B 1); change J.card ≤ _ at h; omega
  have ex {x} (hx : x ∈ U) : tag x ≠ 2 := fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨um hx,e⟩)
  have row (x) (hx : x ∈ U) : (mask G U x).card ≤ if x ∈ J then k else 0 := by
    have dest {y} (hy : y ∈ mask G U x) : (tag x).val+1 = (tag y).val ∨ (tag y).val+1 = (tag x).val :=
      edges x (um hx) y (um (mem_inter.mp hy).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have sub {i j : Fin 4} (ix : tag x = i)
        (only : ∀ y : Fin 4, y ≠ 2 → (i.val+1 = y.val ∨ y.val+1 = i.val) → y = j) : mask G U x ⊆ B j := by
      intro y hy; have hit := dest hy; rw [ix] at hit
      exact mem_filter.mpr ⟨um (mem_inter.mp hy).2,only _ (ex (mem_inter.mp hy).2) hit⟩
    by_cases jx : x ∈ J
    · rw [if_pos jx]; rcases mem_union.mp jx with l|r
      · exact (card_le_card (sub (j := 1) (mem_filter.mp l).2 (by decide))).trans b1.le
      · exact (card_le_card (sub (j := 0) (mem_filter.mp r).2 (by decide))).trans b0.le
    · rw [if_neg jx]
      have n0 : tag x ≠ 0 := fun e => jx (mem_union_left _ (mem_filter.mpr ⟨um hx,e⟩))
      have n1 : tag x ≠ 1 := fun e => jx (mem_union_right _ (mem_filter.mpr ⟨um hx,e⟩))
      have n2 := ex hx
      have three : tag x = 3 := by omega
      have z : mask G U x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
        have hit := dest hy; have ny := ex (mem_inter.mp hy).2
        rw [three] at hit; omega
      rw [z,card_empty]
  have du := sum_le_sum row
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul] at du
  have bound := card_le_card (show U.filter (fun x => x ∈ J) ⊆ J from fun _ h => (mem_filter.mp h).2)
  have product := Nat.mul_le_mul_right k (bound.trans cj)
  have rem : T ∪ U = M := union_sdiff_of_subset tm
  have sep : Disjoint T U := disjoint_left.mpr fun _ t u => (mem_sdiff.mp u).2 t
  have dt (x) (hx : x ∈ T) : (mask G M x).card = (mask G U x).card := by
    have z : mask G T x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ y =>
      it x hx _ (mem_inter.mp y).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp y).1)
    rw [← rem,mask_add G x T U sep,z,card_empty,zero_add]
  have d := sum_congr (s₁ := T) rfl dt
  have ur (x : V) (_ : x ∈ U) : (mask G M x).card = (mask G T x).card + (mask G U x).card :=
    rem ▸ mask_add G x T U sep
  have u := sum_congr (s₁ := U) rfl ur
  rw [sum_add_distrib,internal_sum G U T,← d] at u
  have split := sum_union (f := fun x => (mask G M x).card) sep
  rw [rem,u] at split
  omega

/-- At 88 edges, six degree-nine vertices and two uncovered lows suffice
for the seventeen-deletion bound in a maximal graph with fourteen distinct
open neighborhoods. -/
theorem six_two_uncovered_cut_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card = 2 →
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro A two
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  let C := A ∪ K
  change K.card = 2 at two
  obtain ⟨u,v,_,_,_,_,_,_,_,_,_,_,_,tag,k,small,sig,sizes,path⟩ := six_two_uncovered_path_88 G sat order cap mass six types bad two
  let T := M.filter fun x => tag x = 2
  obtain ⟨len,it,res⟩ := residual_path_switch G tag k (M := M) sizes
    (fun x hx y hy adj => ((path x hx y hy).mp adj).1)
  change T.card = 5-k at len
  change Independent G T at it
  let r := ∑ x ∈ M, (mask G M x).card
  let z := ∑ x ∈ K, (mask G K x).card
  change r ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k at res
  have tm : T ⊆ M := filter_subset _ _
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ak : Disjoint A K := disjoint_left.mpr fun _ ax kx => (mem_compl.mp (mem_sdiff.mp kx).1) ax
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) (adj : G.Adj k a) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have fb : F ⊆ A.biUnion (fun a => G.neighborFinset a) := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 6 at six; omega)
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have outs {f} (hf : f ∈ F) : f ∉ C := by
    obtain ⟨a,ha,n⟩ := mem_biUnion.mp (fb hf)
    intro h; rcases mem_union.mp h with af|kf
    · exact ia a ha f af ((G.mem_neighborFinset _ _).mp n)
    · exact (mem_sdiff.mp kf).2 (fb hf)
  have rem : Cᶜ = F ∪ M := by
    ext x; by_cases fx : x ∈ F
    · simp [fx,outs fx]
    · simp [C,M,fx]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ C := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
    exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  obtain ⟨base,_,degrees⟩ := core_balance G ia ak noAK rem fm support
  change lossOn G univ (fun x => decide (x ∈ C)) = z+r at base
  have ds : Disjoint C T := disjoint_left.mpr fun x cx tx => by
    have mx := tm tx
    exact (mem_union.mp cx).elim (mem_compl.mp (mem_sdiff.mp mx).1)
      (fun kx => (mem_sdiff.mp mx).2 (mem_union_right _ kx))
  have move := shift_into G C T ds it
  rw [base] at move
  have d := sum_congr (s₁ := T) rfl (fun x hx => degrees x (tm hx))
  rw [sum_add_distrib] at d
  change (∑ x ∈ T, (mask G C x).card) + (∑ x ∈ T, (mask G M x).card) = ∑ x ∈ T, G.degree x at d
  have low {x} (h : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have n : G.degree x ≠ 9 := fun eq => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := cap x; omega
  have bound := sum_le_sum (s := T) (fun x hx => low (mem_sdiff.mp (tm hx)).1)
  rw [sum_const,Nat.nsmul_eq_mul,len] at bound
  have dk := sum_le_sum (s := K) (fun x hx => low (mem_sdiff.mp hx).1)
  rw [sum_const,Nat.nsmul_eq_mul,two] at dk
  have balance := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.2.2.1
  change r + 2*(∑ x ∈ K, G.degree x) = 68+z at balance
  apply bad; refine ⟨fun x => decide (x ∈ C ∪ T),?_⟩
  clear * - move res d bound dk balance small
  rcases small with rfl|rfl <;> omega

/-- In the six-high 88-edge layer only three coverage profiles remain. -/
theorem six_remaining_profiles_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    let k := (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).card
    let f := (univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a).card
    (∃ c : V → Bool, lossOn G univ c ≤ 34) ∨
      ((k,f) = (0,2) ∨ (k,f) = (0,3) ∨ (k,f) = (1,3)) := by
  classical
  intro A k f
  rcases six_high_profiles_88 G sat order cap mass six types with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have two : k = 2 := congrArg Prod.fst h
    exact Or.inl (six_two_uncovered_cut_88 G sat order cap mass six types two)

/-- Removing an independent fiber whose complement induces at most a
k-by-k bipartite graph accounts for all but at most k² residual edges. -/
private theorem rectangular_switch {M T L R : Finset V} (k : ℕ) (tm : T ⊆ M)
    (it : Independent G T) (lr : Disjoint L R) (ls : L.card = k) (rs : R.card = k)
    (cover : ∀ x ∈ M \ T, ∀ y ∈ M \ T, G.Adj x y → x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) :
    (∑ x ∈ M, (mask G M x).card) ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k := by
  classical
  let U := M \ T
  let J := L ∪ R
  have cj : J.card = 2*k := by dsimp [J]; rw [card_union_of_disjoint lr,ls,rs]; omega
  have row (x) (hx : x ∈ U) : (mask G U x).card ≤ if x ∈ J then k else 0 := by
    have hit {y} (m : y ∈ mask G U x) := cover x hx y (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    by_cases jx : x ∈ J
    · rw [if_pos jx]; rcases mem_union.mp jx with l|r
      · exact (card_le_card (show mask G U x ⊆ R from fun _ h => ((hit h).resolve_right fun t => disjoint_left.mp lr l t.1).2)).trans rs.le
      · exact (card_le_card (show mask G U x ⊆ L from fun _ h => ((hit h).resolve_left fun t => disjoint_left.mp lr t.1 r).2)).trans ls.le
    · rw [if_neg jx,show mask G U x = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h => jx
        ((hit h).elim (fun t => mem_union_left _ t.1) (fun t => mem_union_right _ t.1)),card_empty]
  have du := sum_le_sum row
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul] at du
  have bound := card_le_card (show U.filter (fun x => x ∈ J) ⊆ J from fun _ h => (mem_filter.mp h).2)
  have product := Nat.mul_le_mul_right k (bound.trans cj.le)
  have rem : T ∪ U = M := union_sdiff_of_subset tm
  have sep : Disjoint T U := disjoint_left.mpr fun _ t u => (mem_sdiff.mp u).2 t
  have dt (x) (hx : x ∈ T) : (mask G M x).card = (mask G U x).card := by
    have z : mask G T x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ y =>
      it x hx _ (mem_inter.mp y).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp y).1)
    rw [← rem,mask_add G x T U sep,z,card_empty,zero_add]
  have d := sum_congr (s₁ := T) rfl dt
  have ur (x : V) (_ : x ∈ U) : (mask G M x).card = (mask G T x).card + (mask G U x).card :=
    rem ▸ mask_add G x T U sep
  have u := sum_congr (s₁ := U) rfl ur
  rw [sum_add_distrib,internal_sum G U T,← d] at u
  have split := sum_union (f := fun x => (mask G M x).card) sep
  rw [rem,u] at split
  omega

private theorem two_split_switch (ht : G.CliqueFree 3) (M A : Finset V) (a : V) (aa : a ∈ A)
    (non : ∀ x ∈ M, (mask G A x).Nonempty) (proper : ∀ x ∈ M, mask G A x ≠ A)
    (bal : ∀ P ⊆ A, (M.filter (fun x => mask G A x = P)).card = (M.filter (fun x => mask G A x = A \ P)).card)
    (pair : (M.image (fun x => orient A a (mask G A x))).card = 2) :
    ∃ (T : Finset V) (k : ℕ), T ⊆ M ∧ Independent G T ∧ 0 < k ∧ k ≤ T.card ∧
      M.card = 2*(T.card+k) ∧ (∑ x ∈ M, (mask G M x).card) ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k := by
  classical
  let H := mask G A
  let C := M.image (fun x => orient A a (H x))
  let fiber (P : Finset V) := M.filter (fun x => H x = P)
  let w (P : Finset V) := (fiber P).card
  change C.card = 2 at pair
  change ∀ P ⊆ A, w P = w (A \ P) at bal
  obtain ⟨B,D,ne,eq⟩ := card_eq_two.mp pair
  obtain ⟨P,Q,pq,ce,le⟩ : ∃ P Q, P ≠ Q ∧ C = {P,Q} ∧ w P ≤ w Q := by
    by_cases h : w B ≤ w D
    · exact ⟨B,D,ne,eq,h⟩
    · exact ⟨D,B,ne.symm,eq.trans (Finset.pair_comm _ _),by omega⟩
  have pc : P ∈ C := by simp [ce]
  have qc : Q ∈ C := by simp [ce]
  have cols := orient_properties M A H a aa (fun _ _ => inter_subset_right) non proper
  obtain ⟨ap,pa,pp⟩ := cols P pc
  obtain ⟨aq,qa,qp⟩ := cols Q qc
  obtain ⟨sz,pos,_,_⟩ := paired_capacity G ht M A a aa non proper bal
  change M.card = 2*(∑ X ∈ C, w X) at sz
  change ∀ X ∈ C, 0 < w X at pos
  rw [ce,sum_pair pq] at sz
  have mixed : ∃ X Y : Finset V, (X=Q ∧ Y=A\Q ∨ X=A\Q ∧ Y=Q) ∧
      ¬ Disjoint Y P ∧ ¬ Disjoint Y (A\P) := by
    by_cases sub : Q ⊆ P
    · obtain ⟨v,pv,nv⟩ := not_subset.mp (show ¬ P ⊆ Q from fun s => pq (Subset.antisymm s sub))
      obtain ⟨t,at',nt⟩ := not_subset.mp (show ¬ A ⊆ P from fun s => pp (Subset.antisymm pa s))
      exact ⟨Q,A\Q,Or.inl ⟨rfl,rfl⟩,fun h => disjoint_left.mp h (mem_sdiff.mpr ⟨pa pv,nv⟩) pv,
        fun h => disjoint_left.mp h (mem_sdiff.mpr ⟨at',fun qt => nt (sub qt)⟩) (mem_sdiff.mpr ⟨at',nt⟩)⟩
    · obtain ⟨v,qv,nv⟩ := not_subset.mp sub
      exact ⟨A\Q,Q,Or.inr ⟨rfl,rfl⟩,fun h => disjoint_left.mp h aq ap,
        fun h => disjoint_left.mp h qv (mem_sdiff.mpr ⟨qa qv,nv⟩)⟩
  obtain ⟨X,Y,xy,yp,yn⟩ := mixed
  have count : w X = w Q := by rcases xy with ⟨rfl,_⟩|⟨rfl,_⟩; exact rfl; exact (bal Q qa).symm
  have ynon : Y.Nonempty := by by_contra! empty; exact yp (by simp [empty])
  let T := fiber X
  have tnon : 0 < T.card := by change 0 < w X; rw [count]; exact pos Q qc
  have ind {S : Finset V} (s : S.Nonempty) : Independent G (fiber S) := by
    intro x hx y hy adj
    have ds := mask_disjoint G ht A adj
    change Disjoint (H x) (H y) at ds
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at ds
    obtain ⟨z,hz⟩ := s; exact disjoint_left.mp ds hz hz
  obtain ⟨t,tx⟩ := card_pos.mp tnon
  have xn : X.Nonempty := ((mem_filter.mp tx).2 : H t = X) ▸ non t (mem_filter.mp tx).1
  have lr : Disjoint (fiber P) (fiber (A\P)) := disjoint_left.mpr fun _ l r => by
    have h : P = A\P := (mem_filter.mp l).2.symm.trans (mem_filter.mp r).2
    exact (mem_sdiff.mp (h ▸ ap)).2 ap
  have ent {v} (vm : v ∈ M) : (H v=P ∨ H v=A\P) ∨ (H v=X ∨ H v=Y) := by
    have e : orient A a (H v) ∈ C := mem_image_of_mem _ vm
    rw [ce,mem_insert,mem_singleton] at e
    have side {S : Finset V} (h : orient A a (H v) = S) : H v = S ∨ H v = A\S := by
      by_cases b : a ∈ H v
      · exact Or.inl (by simpa [orient,b] using h)
      · right; have h' : A\H v = S := by simpa [orient,b] using h
        rw [← h',Finset.sdiff_sdiff_eq_self (show H v ⊆ A from inter_subset_right)]
    rcases e with h|h
    · exact Or.inl (side h)
    · right; rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact side h; exact (side h).symm
  have outside {v} (h : v ∈ M\T) : H v=P ∨ H v=A\P ∨ H v=Y := by
    obtain ⟨vm,nt⟩ := mem_sdiff.mp h
    rcases ent vm with s | x | y
    · tauto
    · exact (nt (mem_filter.mpr ⟨vm,x⟩)).elim
    · tauto
  have clash {v u} (vU : v ∈ M\T) (uU : u ∈ M\T) (adj : G.Adj v u) :
      (H v=P ∧ H u=A\P) ∨ (H v=A\P ∧ H u=P) := by
    have ds := mask_disjoint G ht A adj
    change Disjoint (H v) (H u) at ds
    obtain ⟨j,hj⟩ := not_subset.mp (show ¬ A ⊆ P from fun s => pp (Subset.antisymm pa s))
    have nz : (A\P).Nonempty := ⟨j,mem_sdiff.mpr hj⟩
    have pnon : P.Nonempty := ⟨a,ap⟩
    rcases outside vU with h|h|h <;> rcases outside uU with l|l|l <;> rw [h,l] at ds <;>
      first | exact Or.inl ⟨h,l⟩ | exact Or.inr ⟨h,l⟩ | exact (yp ds).elim | exact (yn ds).elim |
        exact (yp ds.symm).elim | exact (yn ds.symm).elim |
        exact (pnon.ne_empty (disjoint_self.mp ds)).elim | exact (nz.ne_empty (disjoint_self.mp ds)).elim |
        exact (ynon.ne_empty (disjoint_self.mp ds)).elim
  have cover (v) (vm : v ∈ M\T) (u) (um : u ∈ M\T) (adj : G.Adj v u) := (clash vm um adj).imp
    (fun h => And.intro (mem_filter.mpr ⟨(mem_sdiff.mp vm).1,h.1⟩ : v ∈ fiber P) (mem_filter.mpr ⟨(mem_sdiff.mp um).1,h.2⟩ : u ∈ fiber (A\P)))
    (fun h => And.intro (mem_filter.mpr ⟨(mem_sdiff.mp vm).1,h.1⟩ : v ∈ fiber (A\P)) (mem_filter.mpr ⟨(mem_sdiff.mp um).1,h.2⟩ : u ∈ fiber P))
  change T.card = w Q at count
  refine ⟨T,w P,filter_subset _ _,ind xn,pos P pc,by omega,by omega,?_⟩
  exact rectangular_switch G (w P) (filter_subset _ _) (ind xn) lr rfl (bal P pa).symm cover

/-- With a gap budget of two ordered pairs, a single missing edge accounts
for every residual vertex whose neighborhood differs from the mask rule. -/
private theorem unique_gap {M A : Finset V} (non : ∀ x ∈ M, (mask G A x).Nonempty) :
    let H := mask G A
    let miss (x : V) := M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)
    let D := ∑ x ∈ M, (miss x).card
    D ≤ 2 → D ≠ 0 → ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ D = 2 ∧ v ∈ miss u ∧
      ∀ x ∈ M, ∀ y ∈ miss x, (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  classical
  intro H miss D cap notZero
  let B := M.filter fun x => (miss x).Nonempty
  have size : B.card ≤ D := by
    rw [← Nat.cast_id B.card,← sum_boole]; apply sum_le_sum
    intro x hx; split
    · rename_i h; exact card_pos.mpr h
    · omega
  obtain ⟨u,um,hit⟩ : ∃ u ∈ M, (miss u).Nonempty := by
    by_contra! h; apply notZero
    exact sum_eq_zero fun x hx => by rw [show miss x = ∅ from h x hx,card_empty]
  obtain ⟨v,vg⟩ := hit
  have vm := (mem_filter.mp vg).1
  have flip {i j} (im : i ∈ M) (g : j ∈ miss i) : i ∈ miss j := by
    obtain ⟨_,ds,no⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨im,ds.symm,fun e => no e.symm⟩
  have diff {i j} (im : i ∈ M) (g : j ∈ miss i) : i ≠ j := by
    rintro rfl; exact (non i im).ne_empty (disjoint_self.mp (mem_filter.mp g).2.1)
  have uv := diff um vg
  have sub : {u,v} ⊆ B := by
    intro i hi; rw [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl
    · exact mem_filter.mpr ⟨um,v,vg⟩
    · exact mem_filter.mpr ⟨vm,u,flip um vg⟩
  have lower := card_le_card sub; rw [card_pair uv] at lower
  have all : B = {u,v} := (eq_of_subset_of_card_le sub (by rw [card_pair uv]; omega)).symm
  refine ⟨u,um,v,vm,uv,by omega,vg,?_⟩
  intro i im j jg
  have ib : i ∈ B := mem_filter.mpr ⟨im,j,jg⟩
  have jb : j ∈ B := mem_filter.mpr ⟨(mem_filter.mp jg).1,i,flip im jg⟩
  rw [all,mem_insert,mem_singleton] at ib jb
  have ne := diff im jg
  rcases ib with rfl|rfl <;> rcases jb with rfl|rfl <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (ne rfl).elim

/-- If there is just one missing disjoint pair and it lies between the two
heavy complementary fibers, their endpoints must have the uncovered vertex
as a common neighbor. The two small column pairs can supply it at most two
more neighbors. -/
private theorem heavy_gap_limits_neighbors (sat : Maximal (fun L : SimpleGraph V => L.CliqueFree 3) G)
    (A F M : Finset V) (s a : V) (aa : a ∈ A)
    (parts : ∀ x, x ∈ A ∨ x ∈ F ∨ x = s ∨ x ∈ M)
    (avoid : ∀ f ∈ F, ∀ x ∈ M, ¬ G.Adj f x)
    (non : ∀ x ∈ M, (mask G A x).Nonempty) :
    let H := mask G A
    let J := M.image (fun x => orient A a (H x))
    let w (P : Finset V) := (M.filter fun x => H x = P).card
    ∀ P ∈ J, J.card = 3 → (∀ Q ∈ J.erase P, w Q = 1) →
    (∀ Q ⊆ A, w Q = w (A\Q)) →
    ∀ u ∈ M, ∀ v ∈ M, u ≠ v → H u = P → H v = A\P → ¬ G.Adj u v →
    (∀ x ∈ M, ∀ y ∈ M, Disjoint (H x) (H y) → ¬ G.Adj x y →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u)) → (mask G M s).card ≤ 4 := by
  classical
  intro H J w P hp three rest bal u um v vm uv hu hv no unique
  have sub (i : V) : H i ⊆ A := inter_subset_right
  have comp (Q : Finset V) : Disjoint Q (A\Q) := disjoint_left.mpr fun _ q n => (mem_sdiff.mp n).2 q
  have ap : a ∈ P := by
    obtain ⟨x,xm,hx⟩ := mem_image.mp hp
    by_cases h : a ∈ H x <;> simp [← hx,orient,h,aa]
  have common : G.Adj s u ∧ G.Adj s v := by
    obtain ⟨t,nu,nv,cu,cv⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat uv no
    have one : t.card = 1 := by have h := cu.2; rw [card_insert_of_notMem nu] at h; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp one
    have uz : G.Adj u z := cu.1 (by simp) (by simp) (by simpa using nu)
    have vz : G.Adj v z := cv.1 (by simp) (by simp) (by simpa using nv)
    rcases parts z with az|fz|rfl|zm
    · have z1 : z ∈ H u := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uz,az⟩
      have z2 : z ∈ H v := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,az⟩
      rw [hu] at z1; rw [hv] at z2; exact ((mem_sdiff.mp z2).2 z1).elim
    · exact (avoid z fz u um uz.symm).elim
    · exact ⟨uz.symm,vz.symm⟩
    · obtain ⟨b,bz⟩ := non z zm
      have d1 := mask_disjoint G sat.prop A uz
      have d2 := mask_disjoint G sat.prop A vz
      change Disjoint (H u) (H z) at d1; change Disjoint (H v) (H z) at d2
      rw [hu] at d1; rw [hv] at d2
      exact (disjoint_left.mp d2 (mem_sdiff.mpr ⟨sub z bz,disjoint_left.mp d1.symm bz⟩) bz).elim
  let X := mask G M s
  let col (x : V) := orient A a (H x)
  have sx {x} (hx : x ∈ X) : G.Adj s x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have xm {x} (hx : x ∈ X) : x ∈ M := (mem_inter.mp hx).2
  have side {x Q} (h : col x = Q) : H x = Q ∨ H x = A\Q := by
    by_cases b : a ∈ H x
    · exact Or.inl (by simpa [col,orient,b] using h)
    · right; have eq : A\H x = Q := by simpa [col,orient,b] using h
      rw [← eq,Finset.sdiff_sdiff_eq_self (sub x)]
  have same {x y} (hx : x ∈ X) (hy : y ∈ X) : ¬ G.Adj x y := neighbor_independent G sat.prop s x y
    (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have ux : u ∈ X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr common.1,um⟩
  have vx : v ∈ X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr common.2,vm⟩
  have cu : col u = P := by simp [col,hu,orient,ap]
  have cv : col v = P := by
    have pa : P ⊆ A := hu ▸ sub u
    simp [col,hv,orient,ap,Finset.sdiff_sdiff_eq_self pa]
  let part (Q : Finset V) := X.filter fun x => col x = Q
  have heavy : (part P).card ≤ 2 := by
    have inc : part P ⊆ {u,v} := by
      intro x px; obtain ⟨hx,e⟩ := mem_filter.mp px
      rcases side e with h|h
      · have gap := unique x (xm hx) v vm (h ▸ hv ▸ comp P) (same hx vx)
        simp only [mem_insert,mem_singleton]; tauto
      · have gap := unique x (xm hx) u um (h ▸ hu ▸ (comp P).symm) (same hx ux)
        simp only [mem_insert,mem_singleton]; tauto
    simpa only [card_pair uv] using card_le_card inc
  have light (Q) (qe : Q ∈ J.erase P) : (part Q).card ≤ 1 := by
    obtain ⟨qp,qj⟩ := mem_erase.mp qe
    have qa : Q ⊆ A := by
      obtain ⟨x,xm,h⟩ := mem_image.mp qj
      rw [← h]; unfold orient; split <;> first | exact sub _ | exact sdiff_subset
    have one := rest Q qe
    have two := bal Q qa
    have eql {x y Z} (hx : x ∈ X) (hy : y ∈ X) (ex : H x=Z) (ey : H y=Z) (wz : w Z=1) : x=y :=
      card_le_one.mp wz.le _ (mem_filter.mpr ⟨xm hx,ex⟩) _ (mem_filter.mpr ⟨xm hy,ey⟩)
    apply card_le_one.mpr
    intro x px y py
    obtain ⟨hx,ex⟩ := mem_filter.mp px; obtain ⟨hy,ey⟩ := mem_filter.mp py
    have noGap (dis : Disjoint (H x) (H y)) : False := by
      have g := unique x (xm hx) y (xm hy) dis (same hx hy)
      rcases g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> first | exact qp (ex.symm.trans cu) | exact qp (ex.symm.trans cv)
    rcases side ex with h|h <;> rcases side ey with l|l
    · exact eql hx hy h l one
    · exact (noGap (by rw [h,l]; exact comp Q)).elim
    · exact (noGap (by rw [h,l]; exact (comp Q).symm)).elim
    · exact eql hx hy h l (by omega)
  have total := sum_fiberwise_of_maps_to (s := X) (t := J) (g := col)
    (fun x hx => mem_image_of_mem _ (xm hx)) (fun _ => (1 : ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at total
  change (∑ Q ∈ J, (part Q).card) = X.card at total
  have er := sum_erase_add J (fun Q => (part Q).card) hp
  have small := sum_le_sum light
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hp,three] at small
  change X.card ≤ 4; omega

private theorem heavy_internal_types (ht : G.CliqueFree 3) (M A P E : Finset V)
    (pn : P.Nonempty) (size : M.card = 12)
    (w1 : (M.filter (fun x => mask G A x = P)).card = 4)
    (w2 : (M.filter (fun x => mask G A x = A\P)).card = 4)
    (clean : ∀ x ∈ M, (mask G A x = P ∨ mask G A x = A\P) → x ∉ E →
      ∀ y ∈ M, Disjoint (mask G A x) (mask G A y) → G.Adj x y) :
    (M.image (fun x => mask G M x)).card ≤ 6+E.card := by
  classical
  let H := mask G A
  let h0 := M.filter (fun x => H x=P)
  let h1 := M.filter (fun x => H x=A\P)
  let L := M \ (h0 ∪ h1)
  let n := mask G M
  let decode (S : Finset V) := M.filter (fun y => Disjoint S (H y))
  have c0 : h0.card = 4 := w1
  have c1 : h1.card = 4 := w2
  have dis : Disjoint h0 h1 := disjoint_left.mpr fun x f g => by
    obtain ⟨a,ap⟩ := pn
    have eq : P = A\P := (mem_filter.mp f).2.symm.trans (mem_filter.mp g).2
    exact (mem_sdiff.mp (eq ▸ ap)).2 ap
  have lsize : L.card = 4 := by
    have l := card_sdiff_of_subset (union_subset (show h0 ⊆ M from filter_subset _ _) (show h1 ⊆ M from filter_subset _ _))
    change L.card = M.card - (h0 ∪ h1).card at l
    rw [size,card_union_of_disjoint dis,c0,c1] at l; exact l
  have pool : M.image n ⊆ (L.image n ∪ E.image n) ∪ {decode P,decode (A\P)} := by
    intro S h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    by_cases ex : x ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ex))
    by_cases half : x ∈ h0 ∪ h1
    · have side : H x = P ∨ H x = A\P := by
        rcases mem_union.mp half with f|f
        · exact Or.inl (mem_filter.mp (show x ∈ M.filter (fun z => H z=P) from f)).2
        · exact Or.inr (mem_filter.mp (show x ∈ M.filter (fun z => H z=A\P) from f)).2
      have eq : n x = decode (H x) := by
        ext y; constructor
        · intro h; exact mem_filter.mpr ⟨(mem_inter.mp h).2,mask_disjoint G ht A ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
        · intro h; obtain ⟨my,ds⟩ := mem_filter.mp h
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (clean x hx side ex y my ds),my⟩
      apply mem_union_right; rw [eq]; rcases side with h|h <;> simp [h]
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (show x ∈ L from mem_sdiff.mpr ⟨hx,half⟩)))
  have nall := card_le_card pool
  have ab := card_union_le (L.image n) (E.image n)
  have abc := card_union_le (L.image n ∪ E.image n) ({decode P,decode (A\P)} : Finset (Finset V))
  have lc : (L.image n).card ≤ L.card := card_image_le
  have ec : (E.image n).card ≤ E.card := card_image_le
  have last := card_insert_le (decode P) ({decode (A\P)} : Finset (Finset V))
  rw [card_singleton] at last
  change (M.image n).card ≤ _; omega

/-- In both tight profiles with at most one uncovered low, two complementary mask pairs already give a seventeen-deletion cut. A counterexample needs at least three pairs. -/
theorem six_balanced_columns_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    F.card = K.card+2 → K.card ≤ 1 → ∀ a ∈ A,
      3 ≤ (M.image (fun x => orient A a (mask G A x))).card := by
  classical
  intro A F K M tight smallK a aa
  let C := A ∪ K
  let H := mask G A
  let J := M.image (fun x => orient A a (H x))
  let N := fun x => G.neighborFinset x
  change 3 ≤ J.card
  by_contra! few
  have twoMax : J.card ≤ 2 := by omega
  let r := ∑ x ∈ M, (mask G M x).card
  let z := ∑ x ∈ K, (mask G K x).card
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ak : Disjoint A K := disjoint_left.mpr fun _ ax kx => (mem_compl.mp (mem_sdiff.mp kx).1) ax
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) (adj : G.Adj k a) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have fb : F ⊆ A.biUnion (fun a => G.neighborFinset a) := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 6 at six; omega)
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have outs {f} (hf : f ∈ F) : f ∉ C := by
    obtain ⟨a,ha,n⟩ := mem_biUnion.mp (fb hf)
    intro h; rcases mem_union.mp h with af|kf
    · exact ia a ha f af ((G.mem_neighborFinset _ _).mp n)
    · exact (mem_sdiff.mp kf).2 (fb hf)
  have rem : Cᶜ = F ∪ M := by
    ext x; by_cases fx : x ∈ F
    · simp [fx,outs fx]
    · simp [C,M,fx]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ C := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
    exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have parts (v) : v ∈ A ∨ v ∈ F ∨ v ∈ K ∨ v ∈ M := by
    by_cases av : v ∈ A; · exact Or.inl av
    by_cases fv : v ∈ F; · exact Or.inr (Or.inl fv)
    by_cases kv : v ∈ K; · exact Or.inr (Or.inr (Or.inl kv))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr av,fun h => (mem_union.mp h).elim fv kv⟩)))
  have mc : M ⊆ Cᶜ := rem ▸ subset_union_right
  have avoid (f) (hf : f ∈ F) (v) (hv : v ∈ M) (edge : G.Adj f v) : False :=
    mem_compl.mp (mc hv) (support f hf ((G.mem_neighborFinset _ _).mpr edge))
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  have bal := six_complementary_88 G sat.prop order cap mass six bad tight
  have ik : Independent G K := by
    intro x hx y hy e
    exact e.ne (Finset.card_le_one.mp smallK x hx y hy)
  have joint : Independent G C := by
    intro x hx y hy e; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay e
    · exact noAK y ky x ax e.symm
    · exact noAK x kx y ay e
    · exact ik x kx y ky e
  have pair : J.card = 2 := by
    by_contra neq
    have one : J.card ≤ 1 := by omega
    have mt := few_low_types G sat A F K M a parts avoid non twoMax
    change (M.image N).card ≤ 2*J.card*2^K.card at mt
    have ft : (F.image N).card ≤ 1 := by
      have sub : F.image N ⊆ {C} := by
        intro S h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        exact mem_singleton.mpr (complete_to_independent G sat joint (outs hf) (support f hf))
      simpa only [card_singleton] using card_le_card sub
    have unionAll : C ∪ (F ∪ M) = univ := by rw [← rem,union_compl]
    have count := card_union_le (C.image N) (F.image N ∪ M.image N)
    have lt := card_union_le (F.image N) (M.image N)
    have ct : (C.image N).card ≤ C.card := card_image_le
    have sz : C.card = 6+K.card := by rw [show C=A∪K from rfl,card_union_of_disjoint ak,six]
    change 14 ≤ (univ.image N).card at types
    rw [← unionAll,Finset.image_union (f := N) C (F ∪ M),Finset.image_union (f := N) F M] at types
    rcases (show K.card = 0 ∨ K.card = 1 by omega) with h|h <;> rw [h] at mt <;> omega
  obtain ⟨T,k,tm,it,positive,sm,length,res⟩ := two_split_switch G sat.prop M A a aa non proper bal pair
  change r ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k at res
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr (fun h => outs hf (mem_union_left _ h))
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => outs f (mem_union_right _ k)
  have sz := card_sdiff_of_subset (union_subset fl (show K ⊆ Aᶜ from sdiff_subset))
  change M.card = Aᶜ.card - (F ∪ K).card at sz
  rw [card_union_of_disjoint fk,card_compl,order,six] at sz
  obtain ⟨base,_,degrees⟩ := core_balance G ia ak noAK rem fm support
  change lossOn G univ (fun x => decide (x ∈ C)) = z+r at base
  have ds : Disjoint C T := disjoint_left.mpr fun x cx tx => by
    have mx := tm tx
    exact (mem_union.mp cx).elim (mem_compl.mp (mem_sdiff.mp mx).1)
      (fun kx => (mem_sdiff.mp mx).2 (mem_union_right _ kx))
  have move := shift_into G C T ds it
  rw [base] at move
  have d := sum_congr (s₁ := T) rfl (fun x hx => degrees x (tm hx))
  rw [sum_add_distrib] at d
  change (∑ x ∈ T, (mask G C x).card) + (∑ x ∈ T, (mask G M x).card) = ∑ x ∈ T, G.degree x at d
  have low {x} (h : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have n : G.degree x ≠ 9 := fun eq => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := cap x; omega
  have bound := sum_le_sum (s := T) (fun x hx => low (mem_sdiff.mp (tm hx)).1)
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  have dk := sum_le_sum (s := K) (fun x hx => low (mem_sdiff.mp hx).1)
  rw [sum_const,Nat.nsmul_eq_mul] at dk
  have balance := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.2.2.1
  change r + 2*(∑ x ∈ K, G.degree x) = 68+z at balance
  apply bad; refine ⟨fun x => decide (x ∈ C ∪ T),?_⟩
  clear * - move res d bound dk balance smallK positive sm length sz tight
  have cases : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with rfl|rfl|rfl <;> omega


/-- The single-uncovered profile in the six-high layer admits a cut with at most seventeen undirected errors. -/
theorem six_one_uncovered_cut_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    K.card = 1 → ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  intro A K one
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  by_contra bad
  let M := Aᶜ \ (F ∪ K)
  let C := A ∪ K
  let N := fun x => G.neighborFinset x
  let H := mask G A
  let fiber (S : Finset V) := M.filter fun x => H x=S
  let w (S : Finset V) := (fiber S).card
  have profile := six_remaining_profiles_88 G sat order cap mass six types
  have f3 : F.card = 3 := by
    rcases profile with cut|p|p|p
    · exact (bad cut).elim
    all_goals change (K.card,F.card) = _ at p; simp only [Prod.mk.injEq] at p; omega
  have tight : F.card = K.card+2 := by omega
  have smallK := one.le
  obtain ⟨s,ks⟩ := card_eq_one.mp one
  have sk : s ∈ K := by simp [ks]
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card=6 at six; omega)
  let J := M.image (fun x => orient A a (H x))
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ak : Disjoint A K := disjoint_left.mpr fun _ ax kx => (mem_compl.mp (mem_sdiff.mp kx).1) ax
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) (adj : G.Adj k a) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have fb : F ⊆ A.biUnion (fun a => G.neighborFinset a) := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 6 at six; omega)
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have outs {f} (hf : f ∈ F) : f ∉ C := by
    obtain ⟨a,ha,n⟩ := mem_biUnion.mp (fb hf)
    intro h; rcases mem_union.mp h with af|kf
    · exact ia a ha f af ((G.mem_neighborFinset _ _).mp n)
    · exact (mem_sdiff.mp kf).2 (fb hf)
  have rem : Cᶜ = F ∪ M := by
    ext x; by_cases fx : x ∈ F
    · simp [fx,outs fx]
    · simp [C,M,fx]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ C := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
    exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have parts (v) : v ∈ A ∨ v ∈ F ∨ v ∈ K ∨ v ∈ M := by
    by_cases av : v ∈ A; · exact Or.inl av
    by_cases fv : v ∈ F; · exact Or.inr (Or.inl fv)
    by_cases kv : v ∈ K; · exact Or.inr (Or.inr (Or.inl kv))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr av,fun h => (mem_union.mp h).elim fv kv⟩)))
  have mc : M ⊆ Cᶜ := rem ▸ subset_union_right
  have avoid (f) (hf : f ∈ F) (v) (hv : v ∈ M) (edge : G.Adj f v) : False :=
    mem_compl.mp (mc hv) (support f hf ((G.mem_neighborFinset _ _).mpr edge))
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  have bal : ∀ S ⊆ A, w S = w (A \ S) := six_complementary_88 G sat.prop order cap mass six bad tight
  have ik : Independent G K := by
    intro x hx y hy e
    exact e.ne (Finset.card_le_one.mp smallK x hx y hy)
  have joint : Independent G C := by
    intro x hx y hy e; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay e
    · exact noAK y ky x ax e.symm
    · exact noAK x kx y ay e
    · exact ik x kx y ky e
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr fun af => outs hf (mem_union_left _ af)
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => outs f (mem_union_right _ k)
  have msize := card_sdiff_of_subset (union_subset fl (show K ⊆ Aᶜ from sdiff_subset))
  change M.card = Aᶜ.card - (F ∪ K).card at msize
  rw [card_union_of_disjoint fk,card_compl,order,six,f3,one] at msize
  let r := ∑ x ∈ M, (mask G M x).card
  let miss (x : V) := M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)
  let D := ∑ x ∈ M, (miss x).card
  have zk : (mask G K s).card = 0 := by simp [mask,ks]
  have balance := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.2.2.1
  change r + 2*(∑ x ∈ K, G.degree x) = 68+∑ x ∈ K, (mask G K x).card at balance
  rw [ks,sum_singleton,sum_singleton,← ks,zk] at balance
  have low : G.degree s ≤ 8 := by
    have n : G.degree s ≠ 9 := fun eq => (mem_compl.mp (mem_sdiff.mp sk).1) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := cap s; omega
  let capSum := ∑ X ∈ J, ∑ Y ∈ J, w X*w Y*block A X Y
  have iden := paired_disjoint_count M A H a aa (fun _ _ => inter_subset_right) bal
  rw [counted_missing G sat.prop M A] at iden
  change r+D = capSum at iden
  have ⟨sz,pos,_,ceiling⟩ := paired_capacity G sat.prop M A a aa non proper bal
  change M.card = 2 * (∑ S ∈ J, w S) at sz
  change ∀ S ∈ J, 0 < w S at pos
  have total : (∑ S ∈ J, w S) = 6 := by omega
  change capSum ≤ (∑ S ∈ J, w S)*(∑ S ∈ J, w S) + ∑ S ∈ J, w S*w S at ceiling
  rw [total] at ceiling
  have ⟨up,heavy⟩ := weight_shape J w 6 total pos (Or.inl ⟨rfl,by omega⟩)
  have many := six_balanced_columns_88 G sat order cap mass six types bad tight smallK a aa
  change 3 ≤ J.card at many
  have three : J.card=3 := by omega
  obtain ⟨P,hp,big,rest⟩ := heavy three
  have wp : w P=4 := by omega
  have cols := orient_properties M A H a aa (fun _ _ => inter_subset_right) non proper
  obtain ⟨ap,pa,_⟩ := cols P hp
  have wc : w (A\P)=4 := by rw [← bal P pa,wp]
  have sq := sum_erase_add J (fun S => w S*w S) hp
  have oth : (∑ S ∈ J.erase P, w S*w S) = (J.erase P).card := by
    simp only [sum_congr rfl (fun S (h : S ∈ J.erase P) => show w S*w S = 1 by rw [rest S h]),
      sum_const,Nat.nsmul_eq_mul,mul_one]
  rw [oth,card_erase_of_mem hp,three,wp] at sq
  have budget : D ≤ 2 := by omega
  have full (x) (hx : x ∈ A) (f) (hf : f ∈ F) : G.Adj x f :=
    (G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 x hx)
  let rows := A.image (fun x => J.filter (fun S => x ∈ S))
  have hr := high_row_count G A F K M a parts ia full (fun x hx y hy e => noAK y hy x hx e.symm)
  change (A.image N).card ≤ rows.card at hr
  have trade := row_defect_and_five A J a w P 4 D cols three hp wp rest (by change 52+D ≤ capSum; omega) (Or.inl rfl)
  change rows.card+D ≤ 6 ∧ rows.card ≤ 5 at trade
  have typeBound := independent_core_image_types G sat C F M joint rem support
  change (univ.image N).card ≤ (C.image N).card + 1 + (M.image (fun x => mask G M x)).card at typeBound
  have ck : (C.image N).card ≤ (A.image N).card+1 := by
    have z := card_union_le (A.image N) (K.image N)
    have lk : (K.image N).card ≤ K.card := card_image_le
    rw [show C=A∪K from rfl,image_union]; omega
  change 14 ≤ (univ.image N).card at types
  have mt (E : Finset V) := heavy_internal_types G sat.prop M A P E ⟨a,ap⟩ msize wp wc
  by_cases zero : D=0
  · have small := mt ∅ (by
      intro x hx side notE y hy ds
      by_contra no
      have gap : y ∈ miss x := mem_filter.mpr ⟨hy,ds,no⟩
      have n := card_pos.mpr (show (miss x).Nonempty from ⟨_,gap⟩)
      have ub := single_le_sum (s := M) (f := fun x => (miss x).card) (fun _ _ => Nat.zero_le _) hx
      change _ ≤ D at ub; omega)
    rw [card_empty] at small
    omega
  obtain ⟨u,um,v,vm,uv,d2,vg,uniq⟩ := unique_gap G non budget zero
  change D=2 at d2
  have no := (mem_filter.mp vg).2.2
  have ds := (mem_filter.mp vg).2.1
  change Disjoint (H u) (H v) at ds
  let heavySide (x : V) := H x=P ∨ H x=A\P
  have notBoth : ¬ (heavySide u ∧ heavySide v) := by
    rintro ⟨uh,vh⟩
    have sd : G.degree s = 8 := by omega
    have ft : F ⊆ N s := by
      intro f hf
      have twins := complete_to_independent G sat joint (outs hf) (support f hf)
      have sf : s ∈ G.neighborFinset f := by rw [twins]; exact mem_union_right _ sk
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp sf).symm
    have nsub : N s ⊆ F ∪ M := by
      intro x hx; rcases parts x with ax|fx|kx|mx
      · exact (noAK s sk x ax ((G.mem_neighborFinset _ _).mp hx)).elim
      · exact mem_union_left _ fx
      · exact (ik s sk x kx ((G.mem_neighborFinset _ _).mp hx)).elim
      · exact mem_union_right _ mx
    have count := mask_add G s F M fm
    rw [show mask G (F ∪ M) s = N s from inter_eq_left.mpr nsub,
      show mask G F s = F from inter_eq_right.mpr ft,G.card_neighborFinset_eq_degree,sd,f3] at count
    have ps (x) : x ∈ A ∨ x ∈ F ∨ x=s ∨ x ∈ M := by
      rcases parts x with ax|fx|kx|mx
      · exact Or.inl ax
      · exact Or.inr (Or.inl fx)
      · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp (ks ▸ kx))))
      · exact Or.inr (Or.inr (Or.inr mx))
    have gap (x) (mx : x ∈ M) (y) (my : y ∈ M) (d : Disjoint (H x) (H y)) (e : ¬ G.Adj x y) :=
      uniq x mx y (mem_filter.mpr ⟨my,d,e⟩)
    have h := heavy_gap_limits_neighbors G sat A F M s a aa ps avoid non P hp three rest bal
    have cp : (A\P).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber (A\P)).card by change 0 < w (A\P); omega)
      exact ((mem_filter.mp hx).2 : H x = A\P) ▸ non x (mem_filter.mp hx).1
    rcases uh with uh|uh <;> rcases vh with vh|vh
    · rw [uh,vh] at ds; exact (show P.Nonempty from ⟨a,ap⟩).ne_empty (disjoint_self.mp ds)
    · have n := h u um v vm uv uh vh no gap; omega
    · have n := h v vm u um uv.symm vh uh (fun e => no e.symm) (fun x hx y hy d e =>
        (gap x hx y hy d e).elim (fun z => Or.inr z) (fun z => Or.inl z)); omega
    · rw [uh,vh] at ds; exact cp.ne_empty (disjoint_self.mp ds)
  have bound {x y : V} (light : ¬heavySide x)
      (ends : ∀ z ∈ M, ∀ t ∈ miss z, z=x ∨ z=y) :
      (M.image (fun z => mask G M z)).card ≤ 7 := by
    have b := mt {y} (by
      intro z zm hz outside t tm d
      by_contra e
      rcases ends z zm t (mem_filter.mpr ⟨tm,d,e⟩) with eq|eq
      · exact light (eq ▸ hz)
      · exact outside (mem_singleton.mpr eq))
    simpa only [card_singleton] using b
  have fin : (M.image (fun z => mask G M z)).card ≤ 7 := by
    by_cases h : heavySide u
    · exact bound (x := v) (y := u) (fun v => notBoth ⟨h,v⟩)
        (fun z zm t tg => (uniq z zm t tg).elim (fun p => Or.inr p.1) (fun p => Or.inl p.1))
    · exact bound (x := u) (y := v) h
        (fun z zm t tg => (uniq z zm t tg).elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
  omega


/-- If even one low vertex has no degree-nine neighbor in this six-high
maximal layer, the graph admits a seventeen-deletion cut. -/
theorem six_uncovered_types_cut_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    let A := univ.filter (fun x => G.degree x = 9)
    (Aᶜ \ A.biUnion (fun a => G.neighborFinset a)).Nonempty →
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 34 := by
  classical
  intro A unc
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  have pos : 0 < K.card := card_pos.mpr unc
  rcases (show K.card = 1 ∨ K.card = 2 ∨ 3 ≤ K.card by omega) with one|two|many
  · exact six_one_uncovered_cut_88 G sat order cap mass six types one
  · exact six_two_uncovered_cut_88 G sat order cap mass six types two
  · exact six_uncovered_cut_88 G sat.prop order cap mass six many

/-- A remaining six-high obstruction covers every low. With three common
neighbors the thirteen residual vertices all have degree eight in G and
their induced subgraph cannot be bipartite. -/
theorem six_fully_covered_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K = ∅ ∧ ((F.card = 2 ∧ M.card = 14) ∨
      (F.card = 3 ∧ M.card = 13 ∧ (∀ x ∈ M, G.degree x = 8) ∧
      ∀ S ⊆ M, Independent G S → ¬ Independent G (M\S))) := by
  classical
  intro A F K M
  have empty : K = ∅ := not_nonempty_iff_eq_empty.mp (fun ne => bad (six_uncovered_types_cut_88 G sat order cap mass six types ne))
  have fcases : F.card = 2 ∨ F.card = 3 := by
    rcases six_remaining_profiles_88 G sat order cap mass six types with cut|p|p|p
    · exact (bad cut).elim
    all_goals change (K.card,F.card) = _ at p; simp only [empty,card_empty,Prod.mk.injEq] at p; omega
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 6 at six; omega)
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr fun af =>
    ia a aa f af ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a aa))
  have msize := card_sdiff_of_subset fl
  have defM : M = Aᶜ\F := by simp [M,empty]
  rw [← defM,card_compl,order,six] at msize
  refine ⟨empty,?_⟩
  rcases fcases with two|three
  · exact Or.inl ⟨two,by omega⟩
  right
  have m13 : M.card = 13 := by omega
  have twin (f) (hf : f ∈ F) : G.neighborFinset f = A := by
    refine complete_to_independent G sat ia (mem_compl.mp (fl hf)) ?_
    intro x nx; by_contra ax
    have kx : x ∈ K := by
      refine mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩
      intro b; obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
      exact neighbor_independent G sat.prop j f x ((mem_filter.mp hf).2 j hj) xj ((G.mem_neighborFinset _ _).mp nx)
    rw [empty] at kx; exact notMem_empty _ kx
  let δ (x : V) := 8-G.degree x
  obtain ⟨_,budget,_,alpha⟩ := frontier_88 G sat.prop order cap mass bad
  change (∑ x, δ x) = A.card at budget
  have degreeF (f) (hf : f ∈ F) : δ f = 2 := by
    have d := congrArg Finset.card (twin f hf)
    rw [G.card_neighborFinset_eq_degree,six] at d; simp [δ,d]
  have used := sum_congr (s₁ := F) rfl degreeF
  rw [sum_const,Nat.nsmul_eq_mul,three] at used
  have all := sum_add_sum_compl F δ
  rw [budget,six] at all
  change (∑ x ∈ F, δ x) = 6 at used
  change (∑ x ∈ F, δ x) + (∑ x ∈ Fᶜ, δ x) = 6 at all
  rw [used] at all
  have regular (x) (hx : x ∈ M) : G.degree x = 8 := by
    have xf : x ∈ Fᶜ := mem_compl.mpr fun f => (mem_sdiff.mp hx).2 (mem_union_left _ f)
    have bound := single_le_sum (s := Fᶜ) (f := δ) (fun _ _ => Nat.zero_le _) xf
    have d : δ x = 0 := by omega
    have ne : G.degree x ≠ 9 := fun h => (mem_compl.mp (mem_sdiff.mp hx).1) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have c := cap x; dsimp [δ] at d; omega
  have indF : Independent G F := fun x hx y hy => neighbor_independent G sat.prop a x y
    ((mem_filter.mp hx).2 a aa) ((mem_filter.mp hy).2 a aa)
  have bound (S : Finset V) (sm : S ⊆ M) (is : Independent G S) : S.card ≤ 6 := by
    have no {x y} (xf : x ∈ F) (ys : y ∈ S) (adj : G.Adj x y) : False := by
      have ny := (G.mem_neighborFinset _ _).mpr adj
      rw [twin x xf] at ny; exact mem_compl.mp (mem_sdiff.mp (sm ys)).1 ny
    have fs : Disjoint F S := disjoint_left.mpr fun x f s => (mem_sdiff.mp (sm s)).2 (mem_union_left _ f)
    have unionInd : Independent G (F ∪ S) := by
      intro x hx y hy e; rcases mem_union.mp hx with fx|sx <;> rcases mem_union.mp hy with fy|sy
      · exact indF x fx y fy e
      · exact no fx sy e
      · exact no fy sx e.symm
      · exact is x sx y sy e
    have hi := alpha _ unionInd; rw [card_union_of_disjoint fs,three] at hi; omega
  refine ⟨three,m13,regular,?_⟩
  intro S sm ind ind'
  have l := bound S sm ind
  have r := bound (M\S) sdiff_subset ind'
  rw [card_sdiff_of_subset sm,m13] at r; omega

/-- Two disjoint independent q-sets leave a singleton. A third independent q-set through that singleton forces one side to meet all but at most one residual edge. -/
private theorem covered_odd_sides (ht : G.CliqueFree 3) (M : Finset V) (q e : ℕ)
    (shape : (q=5 ∧ e=25) ∨ (q=6 ∧ e=34)) (size : M.card = 2*q+1)
    (edges : (∑ x ∈ M, (mask G M x).card) = 2*e)
    (cover : ∀ z ∈ M, ∃ S ⊆ M, S.card = q ∧ z ∈ S ∧ Independent G S)
    (P Q : Finset V) (pm : P ⊆ M) (qm : Q ⊆ M) (p6 : P.card = q) (q6 : Q.card = q)
    (ip : Independent G P) (iq : Independent G Q) (pq : Disjoint P Q) :
    ∃ T ⊆ M, T.card = q ∧ Independent G T ∧ e-1 ≤ ∑ x ∈ T, (mask G M x).card := by
  classical
  let d (x : V) := (mask G M x).card
  have sub : P ∪ Q ⊆ M := union_subset pm qm
  obtain ⟨z,sz⟩ := card_eq_one.mp (show (M \ (P ∪ Q)).card = 1 by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint pq,size,p6,q6]; omega)
  have zh : z ∈ M \ (P ∪ Q) := sz ▸ mem_singleton_self _
  obtain ⟨zm,zout⟩ := mem_sdiff.mp zh
  have zp : z ∉ P := fun h => zout (mem_union_left _ h)
  have zq : z ∉ Q := fun h => zout (mem_union_right _ h)
  have parts : P ∪ Q ∪ {z} = M := sz ▸ union_sdiff_of_subset sub
  let X := mask G P z
  let Y := mask G Q z
  have dz : Disjoint (P ∪ Q) {z} := disjoint_singleton_right.mpr zout
  let flag (x : V) : ℕ := if G.Adj z x then 1 else 0
  have ledger (x) : d x = (mask G P x).card + (mask G Q x).card + flag x := by
    change (mask G M x).card = _
    rw [← parts,mask_add G x _ _ dz,mask_add G x _ _ pq]
    by_cases e : G.Adj z x <;> simp [mask,flag,G.adj_comm x z,e]
  have emptyMask {I : Finset V} (ii : Independent G I) {x} (hx : x ∈ I) : mask G I x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => ii x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have rp (x) (hx : x ∈ P) : d x = (mask G Q x).card + flag x := by simpa [emptyMask ip hx] using ledger x
  have rq (x) (hx : x ∈ Q) : d x = (mask G P x).card + flag x := by simpa [emptyMask iq hx] using ledger x
  have rz : d z = X.card + Y.card := by simpa [flag,X,Y] using ledger z
  have flagSum (I : Finset V) : (∑ x ∈ I, flag x) = (mask G I z).card := by
    have eq : I.filter (G.Adj z) = mask G I z := by ext; simp [mask,and_comm]
    simp [flag,eq]
  have sum := sum_union (f := d) dz
  rw [parts,sum_union pq,sum_singleton,rz,sum_congr rfl rp,sum_congr rfl rq,sum_add_distrib,sum_add_distrib,
    flagSum,flagSum,internal_sum G Q P] at sum
  change (∑ x ∈ M, (mask G M x).card) = (_ + X.card) + (_ + Y.card) + (X.card + Y.card) at sum
  let c := ∑ x ∈ P, (mask G Q x).card
  change (∑ x ∈ M, (mask G M x).card) = (c+X.card)+(c+Y.card)+(X.card+Y.card) at sum
  have total : c+X.card+Y.card = e := by omega
  obtain ⟨S,sm,s6,zs,iS⟩ := cover z zm
  let L := P ∩ S
  let R := Q ∩ S
  have lr : Disjoint L R := pq.mono inter_subset_left inter_subset_left
  have ls : L ⊆ S := inter_subset_right
  have rs : R ⊆ S := inter_subset_right
  have sliced : L ∪ R ∪ {z} = S := by
    apply Subset.antisymm (union_subset (union_subset ls rs) (singleton_subset_iff.mpr zs))
    intro i si
    have hi := sm si
    rw [← parts] at hi
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h,si⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h,si⟩))
    · exact mem_union_right _ h
  have zl : Disjoint (L ∪ R) {z} := dz.mono_left (union_subset_union inter_subset_left inter_subset_left)
  have sliceCount := congrArg Finset.card sliced
  rw [card_union_of_disjoint zl,card_union_of_disjoint lr,card_singleton,s6] at sliceCount
  have separated (I : Finset V) : Disjoint (mask G I z) (I ∩ S) :=
    disjoint_left.mpr fun i xi li => iS z zs i (mem_inter.mp li).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp xi).1)
  have capacity (I : Finset V) :
      (mask G I z).card + (I ∩ S).card ≤ I.card := by
    rw [← card_union_of_disjoint (separated I)]
    exact card_le_card (union_subset inter_subset_right inter_subset_left)
  have px : X.card + L.card ≤ q := (capacity P).trans_eq p6
  have qy : Y.card + R.card ≤ q := (capacity Q).trans_eq q6
  have rows (i) (_ : i ∈ P) : (mask G Q i).card + (if i ∈ X then Y.card else 0) +
      (if i ∈ L then R.card else 0) ≤ q := by
    by_cases xi : i ∈ X
    · have nli : i ∉ L := disjoint_left.mp (separated P) xi
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp xi).1
      have sep : Disjoint (mask G Q i) Y := (mask_disjoint G ht Q adj).symm
      simp only [xi,if_true,nli,if_false,Nat.add_zero,← card_union_of_disjoint sep]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq q6
    · by_cases li : i ∈ L
      · have sep : Disjoint (mask G Q i) R := disjoint_left.mpr fun j hj rj =>
          iS i (ls li) j (rs rj) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1)
        simp only [xi,if_false,Nat.add_zero,li,if_true,← card_union_of_disjoint sep]
        exact (card_le_card (union_subset inter_subset_right inter_subset_left)).trans_eq q6
      · simpa only [xi,li,if_false,Nat.add_zero] using
          (card_le_card (show mask G Q i ⊆ Q from inter_subset_right)).trans_eq q6
  have indicator (U : Finset V) (up : U ⊆ P) (n : ℕ) :
      (∑ i ∈ P, if i ∈ U then n else 0) = U.card*n := by
    have heq : P.filter (· ∈ U) = U := by ext i; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨up h,h⟩⟩
    rw [← sum_filter,heq,sum_const,Nat.nsmul_eq_mul]
  have rect := sum_le_sum rows
  rw [sum_add_distrib,sum_add_distrib,indicator X inter_subset_right,indicator L inter_subset_left,
    sum_const,Nat.nsmul_eq_mul,p6] at rect
  change c + X.card*Y.card + L.card*R.card ≤ q*q at rect
  have small : X.card ≤ 1 ∨ Y.card ≤ 1 := by
    by_contra! large
    have h1 := Nat.mul_le_mul_right Y.card (show 2 ≤ X.card by omega)
    have h2 := Nat.mul_le_mul_left X.card (show 2 ≤ Y.card by omega)
    simp only [two_mul,mul_two] at h1 h2
    have xy : X.card+Y.card ≤ X.card*Y.card := by omega
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have lpos : 0 < L.card := by omega
      have rpos : 0 < R.card := by omega
      have pos := Nat.mul_pos lpos rpos
      omega
    ·
      have lr4 : 4 ≤ L.card*R.card := by
        have opts : (L.card=1 ∧ R.card=4) ∨ (L.card=2 ∧ R.card=3) ∨
            (L.card=3 ∧ R.card=2) ∨ (L.card=4 ∧ R.card=1) := by omega
        rcases opts with h|h|h|h <;> rw [h.1,h.2] <;> decide
      omega
  rcases small with x|y
  · refine ⟨Q,qm,q6,iq,?_⟩
    change e-1 ≤ ∑ i ∈ Q, d i
    rw [sum_congr rfl rq,sum_add_distrib,flagSum,internal_sum G Q P]
    change e-1 ≤ c+Y.card
    omega
  · refine ⟨P,pm,p6,ip,?_⟩
    change e-1 ≤ ∑ i ∈ P, d i
    rw [sum_congr rfl rp,sum_add_distrib,flagSum]
    change e-1 ≤ c+X.card
    omega

private theorem covered_thirteen (ht : G.CliqueFree 3) (M : Finset V) (size : M.card = 13)
    (edges : (∑ x ∈ M, (mask G M x).card) = 68)
    (cover : ∀ z ∈ M, ∃ S ⊆ M, S.card = 6 ∧ z ∈ S ∧ Independent G S)
    (P Q : Finset V) (pm : P ⊆ M) (qm : Q ⊆ M) (p6 : P.card = 6) (q6 : Q.card = 6)
    (ip : Independent G P) (iq : Independent G Q) (pq : Disjoint P Q) :
    ∃ T ⊆ M, T.card = 6 ∧ Independent G T ∧ 33 ≤ ∑ x ∈ T, (mask G M x).card :=
  covered_odd_sides G ht M 6 34 (Or.inr ⟨rfl,rfl⟩) size edges cover P Q pm qm p6 q6 ip iq pq

/-- For a maximal triangle-free graph on 22 vertices with 88 edges, degree
cap nine, six vertices of degree nine and at least fourteen neighborhood
types, three common neighbors of the six highs suffice for a 17-edge cut. -/
theorem six_three_common_cut_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (three : (univ.filter (fun x => ∀ a ∈ univ.filter (fun v => G.degree v = 9),
      x ∈ G.neighborFinset a)).card = 3) : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  change A.card = 6 at six
  change F.card = 3 at three
  obtain ⟨empty,profiles⟩ := six_fully_covered_88 G sat order cap mass six types bad
  change K = ∅ at empty
  change (F.card=2 ∧ M.card=14) ∨ (F.card=3 ∧ M.card=13 ∧ _ ∧ _) at profiles
  obtain ⟨_,m13,regular,_⟩ := profiles.resolve_left (fun h => by omega)
  change ∀ x ∈ M, G.degree x = 8 at regular
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < A.card by omega)
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr fun af =>
    ia a₀ ha₀ f af ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a₀ ha₀))
  have defM : M = Aᶜ \ F := by simp [M,empty]
  have rem : Aᶜ = F ∪ M := by rw [defM,union_sdiff_of_subset fl]
  have fm : Disjoint F M := disjoint_left.mpr fun x f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A := by
    intro x nx
    by_contra ax
    have kx : x ∈ K := by
      refine mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩
      intro b
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
      exact neighbor_independent G sat.prop j f x ((mem_filter.mp hf).2 j hj) xj ((G.mem_neighborFinset _ _).mp nx)
    rw [empty] at kx
    exact notMem_empty _ kx
  have degA (a) (aa : a ∈ A) : G.degree a = 9 := (mem_filter.mp aa).2
  have sixM (a) (aa : a ∈ A) : (mask G M a).card = 6 := by
    have outside : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
      ia a aa x ax ((G.mem_neighborFinset _ _).mp hx)
    have ins : F ⊆ G.neighborFinset a := fun f hf => (mem_filter.mp hf).2 a aa
    have split := mask_add G a F M fm
    rw [← rem,show mask G Aᶜ a = G.neighborFinset a from inter_eq_left.mpr outside,
      show mask G F a = F from inter_eq_right.mpr ins,G.card_neighborFinset_eq_degree,degA a aa,three] at split
    omega
  have covered (x) (xm : x ∈ M) : ∃ a ∈ A, x ∈ G.neighborFinset a := by
    apply mem_biUnion.mp
    by_contra miss
    have kx : x ∈ K := mem_sdiff.mpr ⟨(mem_sdiff.mp xm).1,miss⟩
    rw [empty] at kx
    exact notMem_empty _ kx
  have ind (x) : Independent G (mask G M x) := fun i hi j hj => neighbor_independent G sat.prop x i j
    (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have cover (x) (xm : x ∈ M) : ∃ S ⊆ M, S.card = 6 ∧ x ∈ S ∧ Independent G S := by
    obtain ⟨a,aa,xa⟩ := covered x xm
    exact ⟨mask G M a,inter_subset_right,sixM a aa,mem_inter.mpr ⟨xa,xm⟩,ind a⟩
  have edges := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.2.2.1
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 68 + ∑ x ∈ K, (mask G K x).card at edges
  simp only [empty,sum_empty,Nat.mul_zero,Nat.add_zero] at edges
  have big : ∃ h ∈ M, 6 ≤ (mask G M h).card := by
    by_contra! small
    have lim := sum_le_sum (s := M) (fun x hx => show (mask G M x).card ≤ 5 by have := small x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,m13] at lim
    omega
  obtain ⟨h,hm,hd⟩ := big
  obtain ⟨P,ps,p6⟩ := exists_subset_card_eq hd
  obtain ⟨a,aa,ha⟩ := covered h hm
  let Q := mask G M a
  have pq : Disjoint P Q := ((mask_disjoint G sat.prop M ((G.mem_neighborFinset _ _).mp ha)).symm).mono_left ps
  obtain ⟨T,tm,t6,it,internal⟩ := covered_thirteen G sat.prop M m13 edges cover P Q
    (ps.trans inter_subset_right) inter_subset_right p6 (sixM a aa)
    (fun i hi j hj => ind h i (ps hi) j (ps hj)) (ind a) pq
  obtain ⟨base,_,degrees⟩ := core_balance G (K := ∅) ia (by simp) (by simp)
    (by simpa using rem) fm (by simpa using support)
  simp only [union_empty,sum_empty,Nat.zero_add] at base degrees
  rw [edges] at base
  have ds : Disjoint A T := disjoint_left.mpr fun x ax tx => mem_compl.mp (mem_sdiff.mp (tm tx)).1 ax
  have move := shift_into G A T ds it
  rw [base] at move
  have d := sum_congr (s₁ := T) rfl (fun x hx => degrees x (tm hx))
  rw [sum_add_distrib] at d
  have dsix := sum_congr (s₁ := T) rfl (fun x hx => regular x (tm hx))
  rw [sum_const,Nat.nsmul_eq_mul,t6] at dsix
  exact bad ⟨(fun x => decide (x ∈ A ∪ T)),by omega⟩

/-- Under the six-high hypotheses, failure of a 17-edge cut leaves exactly
two common neighbors and fourteen residual vertices, each covered by a high. -/
theorem six_last_profile_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K = ∅ ∧ F.card = 2 ∧ M.card = 14 := by
  intro A F K M
  obtain ⟨empty,cases⟩ := six_fully_covered_88 G sat order cap mass six types bad
  refine ⟨empty,?_⟩
  exact cases.resolve_right (fun h => bad (six_three_common_cut_88 G sat order cap mass six types h.1))

/-- A pair of weight one or two loses two units against the clipped
ten-per-unit bound. With total weight seven and at least three pairs,
only weights three, three and one can attain 68. -/
private theorem clipped_seven {ι : Type*} (J : Finset ι) (w : ι → ℕ)
    (many : 3 ≤ J.card) (pos : ∀ i ∈ J, 0 < w i) (total : ∑ i ∈ J, w i = 7)
    (dense : 68 ≤ ∑ i ∈ J, w i * min (7+w i) 10) :
    J.card = 3 ∧ (∑ i ∈ J, w i*w i) ≤ 19 := by
  classical
  let small (i : ι) : ℕ := if w i ≤ 2 then 1 else 0
  let extra (i : ι) := w i - 3
  have clip (i) (hi : i ∈ J) : w i*min (7+w i) 10 + 2*small i = 10*w i := by
    have h := pos i hi
    by_cases l : w i ≤ 2
    · have v : w i = 1 ∨ w i = 2 := by omega
      rcases v with v|v <;> simp [small,v]
    · simp [small,l,min_eq_right (show 10 ≤ 7+w i by omega),Nat.mul_comm]
  have s := sum_congr rfl clip
  rw [sum_add_distrib,← mul_sum,← mul_sum,total] at s
  have budget : (∑ i ∈ J, small i) ≤ 1 := by omega
  have lower (i) (hi : i ∈ J) : 3 + extra i ≤ w i + 2*small i := by
    have h := pos i hi
    by_cases l : w i ≤ 2 <;> simp only [extra,small,if_pos,if_neg,l,not_false_eq_true,mul_one,mul_zero,Nat.add_zero] <;> omega
  have rank := sum_le_sum lower
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_add_distrib,total,← mul_sum] at rank
  have card : J.card = 3 := by omega
  have cap (i) (hi : i ∈ J) : w i ≤ 3 := by
    have h := single_le_sum (s := J) (f := extra) (fun _ _ => Nat.zero_le _) hi
    change w i - 3 ≤ _ at h
    omega
  have sq (i) (hi : i ∈ J) : w i*w i + 3 ≤ 4*w i := by
    have v : w i = 1 ∨ w i = 2 ∨ w i = 3 := by have := cap i hi; have := pos i hi; omega
    rcases v with h|h|h <;> norm_num [h]
  have h := sum_le_sum sq
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card,← mul_sum,total] at h
  exact ⟨card,by omega⟩

/-- A maximal triangle-free graph on 22 vertices with 88 edges, maximum degree nine,
six vertices of degree nine and at least fourteen neighborhood types admits a cut leaving at most seventeen edges. -/
theorem six_maximal_types_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (six : (univ.filter (fun x => G.degree x = 9)).card = 6)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  change A.card = 6 at six
  obtain ⟨empty,f2,m14⟩ := six_last_profile_88 G sat order cap mass six types bad
  change K = ∅ at empty
  change F.card = 2 at f2
  change M.card = 14 at m14
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < A.card by omega)
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr fun af =>
    ia a₀ ha₀ f af ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a₀ ha₀))
  have defM : M = Aᶜ \ F := by simp [M,empty]
  have rem : Aᶜ = F ∪ M := by rw [defM,union_sdiff_of_subset fl]
  have fm : Disjoint F M := disjoint_left.mpr fun x f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A := by
    intro x nx
    by_contra ax
    have kx : x ∈ K := by
      refine mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩
      intro b
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
      exact neighbor_independent G sat.prop j f x ((mem_filter.mp hf).2 j hj) xj ((G.mem_neighborFinset _ _).mp nx)
    rw [empty] at kx
    exact notMem_empty _ kx
  have edges := (six_common_core_88 G sat.prop order cap mass six bad).2.2.2.2.2.1
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 68 + ∑ x ∈ K, (mask G K x).card at edges
  simp only [empty,sum_empty,Nat.mul_zero,Nat.add_zero] at edges
  let H := mask G A
  let w (P : Finset V) := (M.filter (fun x => H x=P)).card
  let J := M.image (fun x => orient A a₀ (H x))
  have tight : F.card = K.card+2 := by rw [empty,card_empty,f2]
  have bal := six_complementary_88 G sat.prop order cap mass six bad tight
  have ⟨non,proper⟩ := middle_mask_properties G A
  have sub (x) (_ : x ∈ M) : H x ⊆ A := inter_subset_right
  have cols := orient_properties M A H a₀ ha₀ sub non proper
  have ⟨sz,pos,_,ceiling⟩ := paired_capacity G sat.prop M A a₀ ha₀ non proper bal
  change M.card = 2*(∑ P ∈ J, w P) at sz
  change ∀ P ∈ J, 0 < w P at pos
  have total : (∑ P ∈ J, w P) = 7 := by omega
  have many := six_balanced_columns_88 G sat order cap mass six types bad tight (show K.card ≤ 1 by rw [empty,card_empty]; decide) a₀ ha₀
  change 3 ≤ J.card at many
  let D (P : Finset V) := ∑ y ∈ M, sepBit P (H y)
  let g (P : Finset V) := min (D P) (8-P.card)
  have sums := paired_sum M A H a₀ ha₀ sub bal
  have allowed (x) : (mask G M x).card ≤ D (H x) := by
    have e : M.filter (G.Adj x) = mask G M x := by ext; simp [mask,and_comm]
    rw [← e,← Nat.cast_id ((M.filter (G.Adj x)).card),← sum_boole]
    apply sum_le_sum
    intro y _
    by_cases adj : G.Adj x y
    · simp [sepBit,adj,show Disjoint (H x) (H y) from mask_disjoint G sat.prop A adj]
    · simp [adj]
  have lo (x) (hx : x ∈ M) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun e => (mem_compl.mp (mem_sdiff.mp hx).1) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap x
    omega
  obtain ⟨_,_,degrees⟩ := core_balance G (K := ∅) ia (by simp) (by simp)
    (by simpa using rem) fm (by simpa using support)
  simp only [union_empty] at degrees
  have row (x) (hx : x ∈ M) : (mask G M x).card ≤ g (H x) := by
    apply le_min (allowed x)
    have e := degrees x hx
    change (H x).card + (mask G M x).card = G.degree x at e
    have := lo x hx
    omega
  have capD (P) (hp : P ∈ J) : D P + D (A\P) ≤ 7 + w P := by
    obtain ⟨ap,pa,np⟩ := cols P hp
    have one := sums (fun U => sepBit P U)
    have two := sums (fun U => sepBit (A\P) U)
    change D P = _ at one
    change D (A\P) = _ at two
    rw [one,two,← sum_add_distrib]
    have rc (Q) (hq : Q ∈ J) :
        w Q*(sepBit P Q + sepBit P (A\Q)) + w Q*(sepBit (A\P) Q + sepBit (A\P) (A\Q)) ≤
        w Q + (if Q=P then w Q else 0) := by
      obtain ⟨aq,qa,nq⟩ := cols Q hq
      have b := Nat.mul_le_mul_left (w Q) (block_small A P Q ap aq pa qa np nq)
      rw [← Nat.mul_add,← Nat.add_assoc]
      change w Q * block A P Q ≤ _
      by_cases eq : Q=P
      · subst Q; simpa [Nat.mul_two] using b
      · simpa [eq,Ne.symm eq] using b
    exact (sum_le_sum rc).trans_eq (by simp [sum_add_distrib,total,hp])
  have capg (P) (hp : P ∈ J) : g P + g (A\P) ≤ min (7+w P) 10 := by
    have pa := (cols P hp).2.1
    apply le_min
    · exact (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans (capD P hp)
    · have card := card_sdiff_of_subset pa
      have pcap := card_le_card pa
      rw [six] at card pcap
      have h := Nat.add_le_add (min_le_right (D P) (8-P.card)) (min_le_right (D (A\P)) (8-(A\P).card))
      change g P + g (A\P) ≤ _ at h
      omega
  have r := sum_le_sum row
  rw [edges,sums g] at r
  have dense := r.trans (sum_le_sum fun i hi => Nat.mul_le_mul_left (w i) (capg i hi))
  obtain ⟨three,squares⟩ := clipped_seven J w many pos total dense
  let capSum := ∑ P ∈ J, ∑ Q ∈ J, w P*w Q*block A P Q
  change capSum ≤ (∑ P ∈ J,w P)*(∑ P ∈ J,w P) + ∑ P ∈ J,w P*w P at ceiling
  rw [total] at ceiling
  have gaps := paired_disjoint_count M A H a₀ ha₀ sub bal
  rw [counted_missing G sat.prop M A] at gaps
  let miss (x : V) := M.filter fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y
  change (∑ x ∈ M, (mask G M x).card) + (∑ x ∈ M, (miss x).card) = capSum at gaps
  rw [edges] at gaps
  let pool := J ∪ J.image (fun P => A\P)
  let decode (P : Finset V) := M.filter (fun y => Disjoint P (H y))
  have poolH (x) (hx : x ∈ M) : H x ∈ pool := by
    have h : orient A a₀ (H x) ∈ J := mem_image_of_mem _ hx
    by_cases ax : a₀ ∈ H x
    · exact mem_union_left _ (by simpa [orient,ax] using h)
    · have cc : A\H x ∈ J := by simpa [orient,ax] using h
      exact mem_union_right _ (mem_image.mpr ⟨_,cc,Finset.sdiff_sdiff_eq_self (sub x hx)⟩)
  have same (x) (hx : x ∈ M) : mask G M x = decode (H x) := by
    ext y
    constructor
    · intro h
      exact mem_filter.mpr ⟨(mem_inter.mp h).2,mask_disjoint G sat.prop A ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
    · intro h
      obtain ⟨ym,ds⟩ := mem_filter.mp h
      refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,ym⟩
      by_contra no
      have pos := card_pos.mpr (show (miss x).Nonempty from ⟨y,mem_filter.mpr ⟨ym,ds,no⟩⟩)
      have bound := single_le_sum (s := M) (f := fun x => (miss x).card) (fun _ _ => Nat.zero_le _) hx
      omega
  have imageSub : M.image (fun x => mask G M x) ⊆ pool.image decode := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    rw [same x hx]
    exact mem_image_of_mem _ (poolH x hx)
  have mt := (card_le_card imageSub).trans card_image_le
  have psize := card_union_le J (J.image fun P => A\P)
  have csize : (J.image fun P => A\P).card ≤ J.card := card_image_le
  change pool.card ≤ _ at psize
  have bound := independent_core_types G sat A F M ia rem support
  omega

/-- In the maximal degree-nine layer with at least 88 edges and at least
fourteen neighborhood types, a failure of the 17-edge bound must have
exactly 88 edges and exactly seven degree-nine vertices. -/
theorem only_seven_from_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : 88 ≤ G.edgeFinset.card)
    (high : 0 < (univ.filter (fun x => G.degree x = 9)).card)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    G.edgeFinset.card = 88 ∧ (univ.filter (fun x => G.degree x = 9)).card = 7 := by
  classical
  by_cases large : 89 ≤ G.edgeFinset.card
  · obtain ⟨c,hc⟩ := degree_nine_types_from_89 G sat.prop order cap large types
    exact (bad ⟨c,hc⟩).elim
  have m88 : G.edgeFinset.card = 88 := by omega
  have upper := (frontier_88 G sat.prop order cap m88 bad).1
  let A := univ.filter fun x => G.degree x = 9
  change A.card ≤ 7 at upper
  change 0 < A.card at high
  refine ⟨m88,?_⟩
  change A.card = 7
  by_cases few : A.card ≤ 5
  · obtain ⟨c,hc⟩ := one_to_five_nines_88 G sat.prop order cap m88 high few
    exact (bad ⟨c,hc⟩).elim
  by_cases six : A.card = 6
  · exact (bad (six_maximal_types_88 G sat order cap m88 six types)).elim
  omega

/-- In the seven-high 88-edge case all but at most one low vertex are
covered by high neighborhoods. An uncovered vertex has degree three to seven. -/
theorem seven_high_cover_88 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let K := Aᶜ.filter fun x => Disjoint (G.neighborFinset x) A
    K.card ≤ 1 ∧ ∀ x ∈ K, 3 ≤ G.degree x ∧ G.degree x ≤ 7 := by
  classical
  intro A K
  change A.card = 7 at seven
  let δ (x : V) := 8-G.degree x
  have ia := (obstruction_profile G ht order cap bad).1
  change Independent G A at ia
  have da (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  obtain ⟨a,aa⟩ := card_pos.mp (show 0 < A.card by omega)
  have kl : K ⊆ Aᶜ := filter_subset _ _
  have outside {u} (ku : u ∈ K) : G.neighborFinset u ⊆ Aᶜ :=
    fun _ e => mem_compl.mpr (disjoint_left.mp (mem_filter.mp ku).2 e)
  have low {u} (ku : u ∈ K) : G.degree u ≤ 8 := by
    have ne : G.degree u ≠ 9 := fun h => (mem_compl.mp (kl ku)) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap u
    omega
  have ⟨_,budget,near,_⟩ := frontier_88 G ht order cap mass bad
  change (∑ x, δ x) = A.card at budget
  have need : 2 ≤ ∑ x ∈ G.neighborFinset a, δ x := near a aa
  have sep : Disjoint K (G.neighborFinset a) := disjoint_left.mpr fun x kx ex =>
    mem_compl.mp (outside kx ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ex).symm)) aa
  have b := sum_le_sum_of_subset_of_nonneg (f := δ) (subset_univ (K ∪ G.neighborFinset a)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union sep,budget,seven] at b
  have kb : (∑ x ∈ K, δ x) ≤ 5 := by omega
  have shift (U : Finset V) (uk : U ⊆ K) := high_side_balance G A U ia (uk.trans kl)
    (fun hu => outside (uk hu)) da (fun _ hu => low (uk hu)) bad
  constructor
  · by_contra! many
    obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp many
    let U : Finset V := {x,y}
    have u2 : U.card = 2 := card_pair ne
    have uk : U ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
    have bound := shift U uk
    rw [seven,mass,u2] at bound
    have d := sum_le_sum_of_subset_of_nonneg (f := δ) uk (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ U, (8-G.degree x)) ≤ ∑ x ∈ K, δ x at d
    have row (u) (hu : u ∈ U) : (mask G U u).card ≤ 1 := by
      have sub : mask G U u ⊆ U.erase u := fun z hz => mem_erase.mpr
        ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).ne.symm,(mem_inter.mp hz).2⟩
      have n := card_le_card sub
      rw [card_erase_of_mem hu,u2] at n
      exact n
    have ins := sum_le_sum row
    rw [sum_const,u2,Nat.nsmul_eq_mul] at ins
    omega
  · intro x kx
    have bound := shift {x} (singleton_subset_iff.mpr kx)
    have z : mask G {x} x = ∅ := by ext; simp [mask]
    rw [seven,mass,card_singleton,sum_singleton,sum_singleton,z,card_empty] at bound
    have d := single_le_sum (s := K) (f := δ) (fun _ _ => Nat.zero_le _) kx
    change 8-G.degree x ≤ _ at d
    omega

/-- The common high neighbors are twins, with the residual edge count determined by the uncovered vertices. -/
theorem seven_common_core_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    K.card ≤ 1 ∧ 3 + K.card ≤ F.card ∧ F.card ≤ 4 ∧
      (∀ f ∈ F, G.neighborFinset f = A ∪ K) ∧
      (∑ x ∈ M, (mask G M x).card) + 2 * (∑ x ∈ K, G.degree x) = 50 ∧
      (∀ x ∈ M, (mask G M x).card + F.card ≤ 9) ∧
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 9) := by
  classical
  have alpha : ∀ I, Independent G I → I.card ≤ 9 := by
    exact (frontier_88 G sat.prop order cap mass bad).2.2.2
  let A := univ.filter (fun x => G.degree x = 9)
  let K := Aᶜ.filter fun u => Disjoint (G.neighborFinset u) A
  have cov : K.card ≤ 1 ∧ ∀ x ∈ K, G.degree x ≤ G.edgeFinset.card-81 := by
    obtain ⟨size,range⟩ := seven_high_cover_88 G sat.prop order cap mass seven bad
    exact ⟨size,fun x hx => by simpa [mass] using (range x hx).2⟩
  simpa only [mass] using seven_common_core G sat order cap (by omega) seven bad alpha cov

/-- With four common neighbors and full coverage the eleven residual vertices admit a switch meeting at least 24 of their 25 edges. -/
theorem seven_four_common_covered_cut_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (empty : let A := univ.filter fun x => G.degree x = 9
             Aᶜ \ A.biUnion (fun a => G.neighborFinset a) = ∅)
    (four : (univ.filter (fun x => ∀ a ∈ univ.filter (fun v => G.degree v = 9),
      x ∈ G.neighborFinset a)).card = 4) : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  change A.card = 7 at seven
  change F.card = 4 at four
  change K = ∅ at empty
  obtain ⟨_,_,_,twins,edgeCount,_,_⟩ := seven_common_core_88 G sat order cap mass seven bad
  change ∀ f ∈ F, G.neighborFinset f = A ∪ K at twins
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 50 at edgeCount
  have edges : (∑ x ∈ M, (mask G M x).card) = 50 := by simpa [empty] using edgeCount
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < A.card by omega)
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr fun af =>
    ia a₀ ha₀ f af ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 a₀ ha₀))
  have defM : M = Aᶜ \ F := by simp [M,empty]
  have rem : Aᶜ = F ∪ M := by rw [defM,union_sdiff_of_subset fl]
  have fm : Disjoint F M := disjoint_left.mpr fun x f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have m11 : M.card = 11 := by rw [defM,card_sdiff_of_subset fl,card_compl,order,seven,four]
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ A := by simpa [empty] using (twins f hf).subset
  have degA (a) (aa : a ∈ A) : G.degree a = 9 := (mem_filter.mp aa).2
  have fiveM (a) (aa : a ∈ A) : (mask G M a).card = 5 := by
    have outside : G.neighborFinset a ⊆ Aᶜ := fun x hx => mem_compl.mpr fun ax =>
      ia a aa x ax ((G.mem_neighborFinset _ _).mp hx)
    have ins : F ⊆ G.neighborFinset a := fun f hf => (mem_filter.mp hf).2 a aa
    have split := mask_add G a F M fm
    rw [← rem,show mask G Aᶜ a = G.neighborFinset a from inter_eq_left.mpr outside,
      show mask G F a = F from inter_eq_right.mpr ins,G.card_neighborFinset_eq_degree,degA a aa,four] at split
    omega
  have covered (x) (xm : x ∈ M) : ∃ a ∈ A, x ∈ G.neighborFinset a := by
    apply mem_biUnion.mp
    by_contra miss
    have kx : x ∈ K := mem_sdiff.mpr ⟨(mem_sdiff.mp xm).1,miss⟩
    rw [empty] at kx
    exact notMem_empty _ kx
  have ind (x) : Independent G (mask G M x) := fun i hi j hj => neighbor_independent G sat.prop x i j
    (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have cover (x) (xm : x ∈ M) : ∃ S ⊆ M, S.card = 5 ∧ x ∈ S ∧ Independent G S := by
    obtain ⟨a,aa,xa⟩ := covered x xm
    exact ⟨mask G M a,inter_subset_right,fiveM a aa,mem_inter.mpr ⟨xa,xm⟩,ind a⟩
  have big : ∃ h ∈ M, 5 ≤ (mask G M h).card := by
    by_contra! small
    have lim := sum_le_sum (s := M) (fun x hx => show (mask G M x).card ≤ 4 by have := small x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,m11] at lim
    omega
  obtain ⟨h,hm,hd⟩ := big
  obtain ⟨P,ps,p6⟩ := exists_subset_card_eq hd
  obtain ⟨a,aa,ha⟩ := covered h hm
  let Q := mask G M a
  have pq : Disjoint P Q := ((mask_disjoint G sat.prop M ((G.mem_neighborFinset _ _).mp ha)).symm).mono_left ps
  obtain ⟨T,tm,t6,it,internal⟩ := covered_odd_sides G sat.prop M 5 25 (Or.inl ⟨rfl,rfl⟩) m11 edges cover P Q
    (ps.trans inter_subset_right) inter_subset_right p6 (fiveM a aa)
    (fun i hi j hj => ind h i (ps hi) j (ps hj)) (ind a) pq
  obtain ⟨base,_,degrees⟩ := core_balance G (K := ∅) ia (by simp) (by simp)
    (by simpa using rem) fm (by simpa using support)
  simp only [union_empty,sum_empty,Nat.zero_add] at base degrees
  rw [edges] at base
  have ds : Disjoint A T := disjoint_left.mpr fun x ax tx => mem_compl.mp (mem_sdiff.mp (tm tx)).1 ax
  have move := shift_into G A T ds it
  rw [base] at move
  have d := sum_congr (s₁ := T) rfl (fun x hx => degrees x (tm hx))
  rw [sum_add_distrib] at d
  have low (x) (hx : x ∈ T) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun eq => (mem_compl.mp (mem_sdiff.mp (tm hx)).1) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := cap x
    omega
  have dsix := sum_le_sum low
  rw [sum_const,Nat.nsmul_eq_mul,t6] at dsix
  exact bad ⟨(fun x => decide (x ∈ A ∪ T)),by omega⟩

/-- The only surviving U,F,M cardinalities are (0,3,12) and (1,4,10). -/
theorem seven_tight_profiles_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ (∑ x ∈ M, (mask G M x).card) = 50) ∨
      (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) := by
  classical
  intro A F K M
  obtain ⟨k1,lb,ub,twins,edges,_,α⟩ := seven_common_core_88 G sat order cap mass seven bad
  change K.card ≤ 1 at k1
  change 3 + K.card ≤ F.card at lb
  change F.card ≤ 4 at ub
  change ∀ f ∈ F, G.neighborFinset f = A ∪ K at twins
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 50 at edges
  change A.card = 7 at seven
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have da (v) (av : v ∈ A) : G.degree v = 9 := (mem_filter.mp av).2
  have lowN {a} (ha : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := fun _ n => mem_compl.mpr fun h =>
    ia a ha _ h ((G.mem_neighborFinset _ _).mp n)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have fl : F ⊆ Aᶜ := fun _ hf => lowN ha ((mem_filter.mp hf).2 a ha)
  have kl : K ⊆ Aᶜ := sdiff_subset
  have fk : Disjoint F K := disjoint_left.mpr fun f hf hk => (mem_sdiff.mp hk).2
    (mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hf).2 a ha⟩)
  have mc := card_sdiff_of_subset (union_subset fl kl)
  change M.card = _ at mc
  rw [card_compl,order,seven,card_union_of_disjoint fk] at mc
  by_cases empty : K = ∅
  · have k0 : K.card = 0 := by rw [empty,card_empty]
    have ne : F.card ≠ 4 := fun h => bad (seven_four_common_covered_cut_88 G sat order cap mass seven empty h)
    exact Or.inl ⟨empty,by omega,by omega,by simpa [empty] using edges⟩
  · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    exact Or.inr ⟨by omega,by omega,by omega⟩

/-- In either surviving profile the high-neighbor masks occur in equally numerous complementary pairs. -/
theorem seven_complementary_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    ∀ P ⊆ A, (M.filter fun x => mask G A x = P).card = (M.filter fun x => mask G A x = A \ P).card := by
  classical
  intro A F K M P pa
  obtain ⟨_,_,_,_,_,_,α⟩ := seven_common_core_88 G sat order cap mass seven bad
  have cases := seven_tight_profiles_88 G sat order cap mass seven bad
  change (K = ∅ ∧ F.card = 3 ∧ M.card = 12 ∧ _) ∨ (K.card = 1 ∧ F.card = 4 ∧ M.card = 10) at cases
  change A.card = 7 at seven
  have sizes : M.card + 2*F.card = 18 := by rcases cases with ⟨_,f,m,_⟩|⟨_,f,m⟩ <;> omega
  let S (a : V) := G.neighborFinset a
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have sz (a) (ha : a ∈ A) : (S a).card = 9 := (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
  have ind (a : V) : Independent G (S a) := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have bl : A.biUnion S ⊆ Aᶜ := by
    intro x hx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun ax => ia a ha x ax ((G.mem_neighborFinset _ _).mp xa)
  have all := card_sdiff_of_subset bl
  change K.card = Aᶜ.card - (A.biUnion S).card at all
  have le := card_le_card bl
  have ac : Aᶜ.card = 15 := by rw [card_compl,order,seven]
  have top : familyScore S A = 18 := by
    change (A.biUnion S).card + F.card = 18
    rcases cases with ⟨k,_,_,_⟩|⟨_,_,_⟩ <;> first | rw [k,card_empty] at all; omega | omega
  exact complementary_of_tight_core G sat.prop A ia (fun a ha => (mem_filter.mp ha).2) α sizes top P pa

/-- At least three complementary mask pairs are needed in a seven-high obstruction. -/
theorem seven_balanced_columns_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := univ.filter (fun x => G.degree x = 9)
    let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
    let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
    let M := Aᶜ \ (F ∪ K)
    ∀ a ∈ A,
      3 ≤ (M.image (fun x => orient A a (mask G A x))).card := by
  classical
  intro A F K M a aa
  obtain ⟨smallK,_,_,_,balance,_,_⟩ := seven_common_core_88 G sat order cap mass seven bad
  change K.card ≤ 1 at smallK
  change (∑ x ∈ M, (mask G M x).card) + 2*(∑ x ∈ K, G.degree x) = 50 at balance
  have cases := seven_tight_profiles_88 G sat order cap mass seven bad
  change (K=∅ ∧ F.card=3 ∧ M.card=12 ∧ _) ∨ (K.card=1 ∧ F.card=4 ∧ M.card=10) at cases
  let C := A ∪ K
  let H := mask G A
  let J := M.image (fun x => orient A a (H x))
  let N := fun x => G.neighborFinset x
  change 3 ≤ J.card
  by_contra! few
  have twoMax : J.card ≤ 2 := by omega
  let r := ∑ x ∈ M, (mask G M x).card
  let z := ∑ x ∈ K, (mask G K x).card
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ak : Disjoint A K := disjoint_left.mpr fun _ ax kx => (mem_compl.mp (mem_sdiff.mp kx).1) ax
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) (adj : G.Adj k a) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have fb : F ⊆ A.biUnion (fun a => G.neighborFinset a) := by
    obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 7 at seven; omega)
    exact fun x hx => mem_biUnion.mpr ⟨a,ha,(mem_filter.mp hx).2 a ha⟩
  have outs {f} (hf : f ∈ F) : f ∉ C := by
    obtain ⟨a,ha,n⟩ := mem_biUnion.mp (fb hf)
    intro h; rcases mem_union.mp h with af|kf
    · exact ia a ha f af ((G.mem_neighborFinset _ _).mp n)
    · exact (mem_sdiff.mp kf).2 (fb hf)
  have rem : Cᶜ = F ∪ M := by
    ext x; by_cases fx : x ∈ F
    · simp [fx,outs fx]
    · simp [C,M,fx]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : G.neighborFinset f ⊆ C := by
    intro x nx; by_cases ax : x ∈ A
    · exact mem_union_left _ ax
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,?_⟩)
    intro bx; obtain ⟨a,ha,xa⟩ := mem_biUnion.mp bx
    exact neighbor_independent G sat.prop a f x ((mem_filter.mp hf).2 a ha) xa ((G.mem_neighborFinset _ _).mp nx)
  have parts (v) : v ∈ A ∨ v ∈ F ∨ v ∈ K ∨ v ∈ M := by
    by_cases av : v ∈ A; · exact Or.inl av
    by_cases fv : v ∈ F; · exact Or.inr (Or.inl fv)
    by_cases kv : v ∈ K; · exact Or.inr (Or.inr (Or.inl kv))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr av,fun h => (mem_union.mp h).elim fv kv⟩)))
  have mc : M ⊆ Cᶜ := rem ▸ subset_union_right
  have avoid (f) (hf : f ∈ F) (v) (hv : v ∈ M) (edge : G.Adj f v) : False :=
    mem_compl.mp (mc hv) (support f hf ((G.mem_neighborFinset _ _).mpr edge))
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  have bal := seven_complementary_88 G sat order cap mass seven bad
  have ik : Independent G K := by
    intro x hx y hy e
    exact e.ne (Finset.card_le_one.mp smallK x hx y hy)
  have joint : Independent G C := by
    intro x hx y hy e; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay e
    · exact noAK y ky x ax e.symm
    · exact noAK x kx y ay e
    · exact ik x kx y ky e
  have pair : J.card = 2 := by
    by_contra neq
    have one : J.card ≤ 1 := by omega
    have mt := few_low_types G sat A F K M a parts avoid non twoMax
    change (M.image N).card ≤ 2*J.card*2^K.card at mt
    have ft : (F.image N).card ≤ 1 := by
      have sub : F.image N ⊆ {C} := by
        intro S h; obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        exact mem_singleton.mpr (complete_to_independent G sat joint (outs hf) (support f hf))
      simpa only [card_singleton] using card_le_card sub
    have unionAll : C ∪ (F ∪ M) = univ := by rw [← rem,union_compl]
    have count := card_union_le (C.image N) (F.image N ∪ M.image N)
    have lt := card_union_le (F.image N) (M.image N)
    have ct : (C.image N).card ≤ C.card := card_image_le
    have sz : C.card = 7+K.card := by rw [show C=A∪K from rfl,card_union_of_disjoint ak,seven]
    change 14 ≤ (univ.image N).card at types
    rw [← unionAll,Finset.image_union (f := N) C (F ∪ M),Finset.image_union (f := N) F M] at types
    rcases (show K.card = 0 ∨ K.card = 1 by omega) with h|h <;> rw [h] at mt <;> omega
  obtain ⟨T,k,tm,it,positive,sm,length,res⟩ := two_split_switch G sat.prop M A a aa non proper bal pair
  change r ≤ 2*(∑ x ∈ T, (mask G M x).card) + 2*k*k at res
  have fl : F ⊆ Aᶜ := fun f hf => mem_compl.mpr (fun h => outs hf (mem_union_left _ h))
  have fk : Disjoint F K := disjoint_left.mpr fun _ f k => outs f (mem_union_right _ k)
  have sz := card_sdiff_of_subset (union_subset fl (show K ⊆ Aᶜ from sdiff_subset))
  change M.card = Aᶜ.card - (F ∪ K).card at sz
  rw [card_union_of_disjoint fk,card_compl,order,seven] at sz
  obtain ⟨base,_,degrees⟩ := core_balance G ia ak noAK rem fm support
  change lossOn G univ (fun x => decide (x ∈ C)) = z+r at base
  have ds : Disjoint C T := disjoint_left.mpr fun x cx tx => by
    have mx := tm tx
    exact (mem_union.mp cx).elim (mem_compl.mp (mem_sdiff.mp mx).1)
      (fun kx => (mem_sdiff.mp mx).2 (mem_union_right _ kx))
  have move := shift_into G C T ds it
  rw [base] at move
  have d := sum_congr (s₁ := T) rfl (fun x hx => degrees x (tm hx))
  rw [sum_add_distrib] at d
  change (∑ x ∈ T, (mask G C x).card) + (∑ x ∈ T, (mask G M x).card) = ∑ x ∈ T, G.degree x at d
  have low {x} (h : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have n : G.degree x ≠ 9 := fun eq => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := cap x; omega
  have bound := sum_le_sum (s := T) (fun x hx => low (mem_sdiff.mp (tm hx)).1)
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  have orig := seven_high_cover_88 G sat.prop order cap mass seven bad
  have k7 (x) (kx : x ∈ K) : G.degree x ≤ 7 := by
    apply (orig.2 x ?_).2
    apply mem_filter.mpr
    refine ⟨(mem_sdiff.mp kx).1, disjoint_left.mpr ?_⟩
    intro j jx ja
    exact noAK x kx j ja ((G.mem_neighborFinset _ _).mp jx)
  have dk := sum_le_sum k7
  rw [sum_const,Nat.nsmul_eq_mul] at dk
  have iz : z = 0 := sum_eq_zero fun x hx => by
    have eq : mask G K x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ik x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    rw [eq,card_empty]
  change r + 2*(∑ x ∈ K, G.degree x) = 50 at balance
  apply bad; refine ⟨fun x => decide (x ∈ C ∪ T),?_⟩
  rcases cases with ⟨empty,_,size,_⟩|⟨one,_,size⟩
  · rw [empty,sum_empty] at balance
    have choices : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases choices with rfl|rfl|rfl <;> omega
  · have choices : k=1 ∨ k=2 := by omega
    rcases choices with rfl|rfl <;> omega

omit [Fintype V] in
/-- Seven distinct three-bit rows realize all four assignments on each pair
of coordinates. At positive cross-block capacity this is impossible. -/
private theorem capped_three_rows (A : Finset V) (J : Finset (Finset V)) (a : V)
    (w : Finset V → ℕ) (three : J.card = 3) (total : ∑ P ∈ J, w P = 6)
    (w4 : ∀ P ∈ J, w P ≤ 4)
    (cols : ∀ P ∈ J, a ∈ P ∧ P ⊆ A ∧ P ≠ A)
    (dense : 50 ≤ ∑ P ∈ J, ∑ Q ∈ J, w P*w Q*block A P Q) :
    (A.image fun x => J.filter (fun P => x ∈ P)).card ≤ 6 := by
  classical
  have cross : ∃ P ∈ J, ∃ Q ∈ J, P ≠ Q ∧ block A P Q ≠ 0 := by
    by_contra! zero
    have row (P) (hp : P ∈ J) : (∑ Q ∈ J, w P*w Q*block A P Q) ≤ 8*w P := by
      have eq (Q) (hq : Q ∈ J) : w P*w Q*block A P Q = if Q=P then w P*w P*block A P P else 0 := by
        by_cases h : P=Q
        · subst Q; simp
        · simp [zero P hp Q hq h,Ne.symm h]
      rw [sum_congr rfl eq]
      simp only [sum_ite_eq',hp,if_true]
      obtain ⟨ap,pa,np⟩ := cols P hp
      have b := block_small A P P ap ap pa pa np np
      simp only [if_true] at b
      calc
        w P*w P*block A P P ≤ w P*4*2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (w4 P hp)) b
        _ = 8*w P := by omega
    have ub := sum_le_sum row
    rw [← mul_sum,total] at ub
    omega
  obtain ⟨P,hp,Q,hq,pq,compatible⟩ := cross
  have pairSub : ({P,Q} : Finset (Finset V)) ⊆ J := insert_subset hp (singleton_subset_iff.mpr hq)
  obtain ⟨T,eq⟩ := card_eq_one.mp (show (J\{P,Q}).card=1 by rw [card_sdiff_of_subset pairSub,three,card_pair pq])
  have ej : J = {P,Q,T} := by
    have e := union_sdiff_of_subset pairSub
    rw [eq] at e
    rw [← e]; ext U; simp
  let code (x : V) : CubeRow := (decide (x ∈ P),decide (x ∈ Q),decide (x ∈ T))
  let R := A.image code
  have n := triple_row_bound A P Q T J ej
  change _ ≤ R.card at n
  have no : ¬ fullPair R leftBit midBit := fun all => compatible
    (block_zero_of_rows A P Q code leftBit midBit (by simp [code,leftBit]) (by simp [code,midBit]) all)
  unfold fullPair at no
  push Not at no
  obtain ⟨b,c,missing⟩ := no
  let U := univ.filter (fun r : CubeRow => avoids leftBit midBit b c r)
  have subR : R ⊆ U := fun x hx => mem_filter.mpr ⟨mem_univ _,fun h => missing x hx h.1 h.2⟩
  have bound : U.card ≤ 6 := by cases b <;> cases c <;> decide +kernel
  exact n.trans ((card_le_card subR).trans bound)

/-- Seven degree-nine vertices also admit a seventeen-edge cut in the maximal 88-edge layer with at least fourteen neighborhood types. -/
theorem seven_nines_88 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : G.edgeFinset.card = 88)
    (seven : (univ.filter (fun x => G.degree x = 9)).card = 7)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let A := univ.filter (fun x => G.degree x = 9)
  let F := univ.filter fun x => ∀ a ∈ A, x ∈ G.neighborFinset a
  let K := Aᶜ \ A.biUnion (fun a => G.neighborFinset a)
  let M := Aᶜ \ (F ∪ K)
  let H := mask G A
  let N := fun x => G.neighborFinset x
  let C := A ∪ K
  let w (P : Finset V) := (M.filter (fun x => H x=P)).card
  obtain ⟨a,aa⟩ : A.Nonempty := card_pos.mp (show 0 < A.card by change A.card = 7 at seven; omega)
  let J := M.image (fun x => orient A a (H x))
  let rows := A.image (fun x => J.filter (fun P => x ∈ P))
  let miss (x : V) := M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)
  let D := ∑ x ∈ M, (miss x).card
  let r := ∑ x ∈ M, (mask G M x).card
  let capSum := ∑ P ∈ J, ∑ Q ∈ J, w P*w Q*block A P Q
  have ⟨smallK,_,_,twins,balance,_,_⟩ := seven_common_core_88 G sat order cap mass seven bad
  change K.card ≤ 1 at smallK
  change ∀ f ∈ F, N f = C at twins
  change r + 2*(∑ x ∈ K, G.degree x) = 50 at balance
  have cases := seven_tight_profiles_88 G sat order cap mass seven bad
  change (K=∅ ∧ F.card=3 ∧ M.card=12 ∧ r=50) ∨ (K.card=1 ∧ F.card=4 ∧ M.card=10) at cases
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have ak : Disjoint A K := disjoint_left.mpr fun _ ax kx => (mem_compl.mp (mem_sdiff.mp kx).1) ax
  have noAK (k) (hk : k ∈ K) (a) (ha : a ∈ A) (adj : G.Adj k a) : False :=
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr adj.symm⟩)
  have outs {f} (hf : f ∈ F) : f ∉ C := by
    intro fc
    have n : f ∈ N f := by rw [twins f hf]; exact fc
    exact G.loopless.irrefl f ((G.mem_neighborFinset _ _).mp n)
  have rem : Cᶜ = F ∪ M := by
    ext x; by_cases fx : x ∈ F
    · simp [fx,outs fx]
    · simp [C,M,fx]
  have fm : Disjoint F M := disjoint_left.mpr fun _ f m => (mem_sdiff.mp m).2 (mem_union_left _ f)
  have support (f) (hf : f ∈ F) : N f ⊆ C := (twins f hf).subset
  have parts (v) : v ∈ A ∨ v ∈ F ∨ v ∈ K ∨ v ∈ M := by
    by_cases av : v ∈ A; · exact Or.inl av
    by_cases fv : v ∈ F; · exact Or.inr (Or.inl fv)
    by_cases kv : v ∈ K; · exact Or.inr (Or.inr (Or.inl kv))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr av,fun h => (mem_union.mp h).elim fv kv⟩)))
  have ik : Independent G K := by
    intro x hx y hy e
    exact e.ne (Finset.card_le_one.mp smallK x hx y hy)
  have joint : Independent G C := by
    intro x hx y hy e; rcases mem_union.mp hx with ax|kx <;> rcases mem_union.mp hy with ay|ky
    · exact ia x ax y ay e
    · exact noAK y ky x ax e.symm
    · exact noAK x kx y ay e
    · exact ik x kx y ky e
  obtain ⟨non,proper⟩ := middle_mask_properties G A
  have bal : ∀ P ⊆ A, w P = w (A\P) := seven_complementary_88 G sat order cap mass seven bad
  have sub (x) (_ : x ∈ M) : H x ⊆ A := inter_subset_right
  have cols := orient_properties M A H a aa sub non proper
  have many := seven_balanced_columns_88 G sat order cap mass seven types bad a aa
  change 3 ≤ J.card at many
  have ⟨sz,pos,_,ceiling⟩ := paired_capacity G sat.prop M A a aa non proper bal
  change M.card = 2*(∑ P ∈ J,w P) at sz
  change ∀ P ∈ J, 0 < w P at pos
  change capSum ≤ (∑ P ∈ J,w P)*(∑ P ∈ J,w P) + ∑ P ∈ J,w P*w P at ceiling
  have iden := paired_disjoint_count M A H a aa sub bal
  rw [counted_missing G sat.prop M A] at iden
  change r+D = capSum at iden
  have full (x) (hx : x ∈ A) (f) (hf : f ∈ F) : G.Adj x f :=
    (G.mem_neighborFinset _ _).mp ((mem_filter.mp hf).2 x hx)
  have hr := high_row_count G A F K M a parts ia full (fun x hx y hy e => noAK y hy x hx e.symm)
  change (A.image N).card ≤ rows.card at hr
  have finish (three : J.card=3) (hr6 : rows.card + K.card ≤ 6)
      (filled : ∀ x ∈ M, ∀ y ∈ M, Disjoint (H x) (H y) → G.Adj x y) : False := by
    let pool := J ∪ J.image (fun P => A\P)
    let decode (P : Finset V) := M.filter (fun y => Disjoint P (H y))
    have poolH (x) (hx : x ∈ M) : H x ∈ pool := by
      have h : orient A a (H x) ∈ J := mem_image_of_mem _ hx
      by_cases ax : a ∈ H x
      · exact mem_union_left _ (by simpa [orient,ax] using h)
      · have cc : A\H x ∈ J := by simpa [orient,ax] using h
        exact mem_union_right _ (mem_image.mpr ⟨_,cc,Finset.sdiff_sdiff_eq_self (sub x hx)⟩)
    have same (x) (hx : x ∈ M) : mask G M x = decode (H x) := by
      ext y
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_inter.mp h).2,mask_disjoint G sat.prop A ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
      · intro h
        obtain ⟨ym,ds⟩ := mem_filter.mp h
        refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,ym⟩
        exact filled x hx y ym ds
    have imageSub : M.image (fun x => mask G M x) ⊆ pool.image decode := by
      intro m hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      rw [same x hx]
      exact mem_image_of_mem _ (poolH x hx)
    have mt := (card_le_card imageSub).trans card_image_le
    have psize := card_union_le J (J.image fun P => A\P)
    have csize : (J.image fun P => A\P).card ≤ J.card := card_image_le
    change pool.card ≤ _ at psize
    have bound := independent_core_image_types G sat C F M joint rem support
    change (univ.image N).card ≤ (C.image N).card + 1 + (M.image (fun x => mask G M x)).card at bound
    have nk : (K.image N).card ≤ K.card := card_image_le
    have cn := card_union_le (A.image N) (K.image N)
    rw [← image_union] at cn
    change (C.image N).card ≤ _ at cn
    change 14 ≤ (univ.image N).card at types
    omega
  rcases cases with covered|⟨one,four,ten⟩
  ·
    obtain ⟨empty,_,size,edge50⟩ := covered
    have total : (∑ P ∈ J, w P) = 6 := by omega
    let big := J.filter (fun P => 3 ≤ w P)
    let small := J.filter (fun P => w P ≤ 2)
    let excess (P : Finset V) := w P - 1
    have extra (P) (hp : P ∈ J) : excess P + 1 = w P := by have := pos P hp; dsimp [excess]; omega
    have es := sum_congr rfl extra
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,total,mul_one] at es
    have highRow (P) (hp : P ∈ J) : (if 3 ≤ w P then 2 else 0) ≤ excess P := by
      have := extra P hp; split <;> omega
    have hb := sum_le_sum highRow
    have sumBig : (∑ P ∈ J, if 3 ≤ w P then 2 else 0) = big.card*2 := by
      rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    rw [sumBig] at hb
    have partition : small.card + big.card = J.card := by
      have sep : Disjoint small big := disjoint_left.mpr fun _ hp hq => by
        have := (mem_filter.mp hp).2; have := (mem_filter.mp hq).2; omega
      have eq : small ∪ big = J := by
        ext P
        by_cases l : w P ≤ 2
        · simp [small,big,l,show ¬ 3 ≤ w P by omega]
        · simp [small,big,l,show 3 ≤ w P by omega]
      rw [← card_union_of_disjoint sep,eq]
    have big1 : big.card ≤ 1 := by omega
    have small2 : 2 ≤ small.card := by omega
    have w4 (P) (hp : P ∈ J) : w P ≤ 4 := by
      have z := single_le_sum (s := J) (f := excess) (fun _ _ => Nat.zero_le _) hp
      have := extra P hp
      omega
    let avail (P : Finset V) := ∑ y ∈ M, sepBit P (H y)
    let g (P : Finset V) := if w P ≤ 2 then avail P else 8-P.card
    let debt (x : V) := if w (H x) ≤ 2 then (miss x).card else 0
    have sums := paired_sum M A H a aa sub bal
    have roweq (x) : avail (H x) = (mask G M x).card + (miss x).card := by
      have eq : M.filter (G.Adj x) = mask G M x := by ext; simp [mask,and_comm]
      change (∑ y ∈ M, sepBit (H x) (H y)) = (mask G M x).card +
        (M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card
      rw [← eq,← Nat.cast_id ((M.filter (G.Adj x)).card),← sum_boole,
        ← Nat.cast_id ((M.filter (fun y => Disjoint (H x) (H y) ∧ ¬ G.Adj x y)).card),← sum_boole,← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      by_cases adj : G.Adj x y
      · simp [sepBit,adj,show Disjoint (H x) (H y) from mask_disjoint G sat.prop A adj]
      · simp [sepBit,adj]
    obtain ⟨_,_,degrees⟩ := core_balance G ia ak noAK rem fm support
    change ∀ x ∈ M, (mask G C x).card + (mask G M x).card = G.degree x at degrees
    have ca : C = A := by simp [C,empty]
    rw [ca] at degrees
    have row (x) (hx : x ∈ M) : (mask G M x).card + debt x ≤ g (H x) := by
      by_cases l : w (H x) ≤ 2
      · exact le_of_eq (by simpa [debt,g,l] using (roweq x).symm)
      · have ne : G.degree x ≠ 9 := fun h => (mem_compl.mp (mem_sdiff.mp hx).1) (mem_filter.mpr ⟨mem_univ _,h⟩)
        have d := degrees x hx
        change (H x).card + (mask G M x).card = G.degree x at d
        have := cap x
        simp only [g,debt,l,if_false,Nat.add_zero]
        omega
    have capD (P) (hp : P ∈ J) : avail P + avail (A\P) ≤ 6 + w P := by
      obtain ⟨ap,pa,np⟩ := cols P hp
      have one := sums (fun U => sepBit P U)
      have two := sums (fun U => sepBit (A\P) U)
      change avail P = _ at one
      change avail (A\P) = _ at two
      rw [one,two,← sum_add_distrib]
      have rc (Q) (hq : Q ∈ J) :
          w Q*(sepBit P Q + sepBit P (A\Q)) + w Q*(sepBit (A\P) Q + sepBit (A\P) (A\Q)) ≤
          w Q + (if Q=P then w Q else 0) := by
        obtain ⟨aq,qa,nq⟩ := cols Q hq
        have b := Nat.mul_le_mul_left (w Q) (block_small A P Q ap aq pa qa np nq)
        rw [← Nat.mul_add,← Nat.add_assoc]
        change w Q * block A P Q ≤ _
        by_cases eq : Q=P
        · subst Q; simpa [Nat.mul_two] using b
        · simpa [eq,Ne.symm eq] using b
      exact (sum_le_sum rc).trans_eq (by simp [sum_add_distrib,total,hp])
    have gbound (P) (hp : P ∈ J) :
        w P*(g P+g (A\P)) + (if w P ≤ 2 then 2 else 0) ≤ 9*w P := by
      have pa := (cols P hp).2.1
      have wcomp := (bal P pa).symm
      by_cases l : w P ≤ 2
      · simp only [g,wcomp,l,if_true]
        have ub := Nat.mul_le_mul_left (w P) (capD P hp)
        have h : w P = 1 ∨ w P = 2 := by have := pos P hp; omega
        rcases h with h|h <;> rw [h] at ub ⊢ <;> omega
      · simp only [g,wcomp,l,if_false,Nat.add_zero]
        have k := card_sdiff_of_subset pa
        have m := card_le_card pa
        change A.card = 7 at seven
        rw [seven] at k m
        have z := Nat.mul_le_mul_left (w P) (show (8-P.card) + (8-(A\P).card) ≤ 9 by omega)
        simpa [Nat.mul_comm 9] using z
    have agg := sum_le_sum row
    rw [sum_add_distrib,sums g] at agg
    change r + (∑ x ∈ M, debt x) ≤ (∑ P ∈ J, w P*(g P+g (A\P))) at agg
    have endcap := sum_le_sum gbound
    rw [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,← mul_sum,total] at endcap
    change _ + small.card*2 ≤ 9*6 at endcap
    have three : J.card=3 := by omega
    have noLight {x y} (hx : x ∈ M) (hy : y ∈ M) (ds : Disjoint (H x) (H y)) (no : ¬ G.Adj x y) : 3 ≤ w (H x) := by
      by_contra! lite
      have h := card_pos.mpr (show (miss x).Nonempty from ⟨y,mem_filter.mpr ⟨hy,ds,no⟩⟩)
      have p := single_le_sum (s := M) (f := debt) (fun _ _ => Nat.zero_le _) hx
      simp only [debt,if_pos (show w (H x) ≤ 2 by omega)] at p
      change (miss x).card ≤ (∑ x ∈ M, debt x) at p
      omega
    have rowbound := capped_three_rows A J a w three total w4 cols (show 50 ≤ capSum by omega)
    change rows.card ≤ 6 at rowbound
    apply finish three (by simpa [empty] using rowbound)
    intro x hx y hy ds
    by_contra no
    have colBig {u} (hu : u ∈ M) (weight : 3 ≤ w (H u)) : orient A a (H u) ∈ big := by
      refine mem_filter.mpr ⟨mem_image_of_mem _ hu,?_⟩
      by_cases au : a ∈ H u
      · simpa [orient,au] using weight
      · simpa [orient,au,← bal (H u) (sub u hu)] using weight
    have eq := card_le_one.mp big1 _ (colBig hx (noLight hx hy ds no)) _ (colBig hy (noLight hy hx ds.symm (fun e => no e.symm)))
    obtain same|opp := opposite_or_same A a (sub x hx) (sub y hy) eq
    · obtain ⟨j,jx⟩ := non x hx; exact disjoint_left.mp ds jx (same ▸ jx)
    · have ne : x ≠ y := by rintro rfl; exact (non x hx).ne_empty (disjoint_self.mp ds)
      obtain ⟨s,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne no
      have one : s.card=1 := by have h := cx.2; rw [card_insert_of_notMem ix] at h; omega
      obtain ⟨z,rfl⟩ := card_eq_one.mp one
      have xz : G.Adj x z := cx.1 (by simp) (by simp) (by simpa using ix)
      have yz : G.Adj y z := cy.1 (by simp) (by simp) (by simpa using iy)
      rcases parts z with az|fz|kz|mz
      · exact disjoint_left.mp ds (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,az⟩)
          (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,az⟩)
      · have nx := support z fz ((G.mem_neighborFinset _ _).mpr xz.symm)
        rw [ca] at nx
        exact mem_compl.mp (mem_sdiff.mp hx).1 nx
      · rw [empty] at kz; exact notMem_empty _ kz
      · obtain ⟨j,jz⟩ := non z mz
        have jp := disjoint_left.mp (mask_disjoint G sat.prop A yz).symm jz
        have jx : j ∈ H x := by rw [opp]; exact mem_sdiff.mpr ⟨sub z mz jz,jp⟩
        exact disjoint_left.mp (mask_disjoint G sat.prop A xz) jx jz
  · have total : (∑ P ∈ J,w P) = 5 := by omega
    rw [total] at ceiling
    have range := (seven_high_cover_88 G sat.prop order cap mass seven bad).2
    have dk (x) (kx : x ∈ K) : G.degree x ≤ 7 := by
      apply (range x ?_).2
      exact mem_filter.mpr ⟨(mem_sdiff.mp kx).1,disjoint_left.mpr fun j jx ja => noAK x kx j ja ((G.mem_neighborFinset _ _).mp jx)⟩
    have bound := sum_le_sum dk
    rw [sum_const,Nat.nsmul_eq_mul,one] at bound
    have ⟨up,heavy⟩ := weight_shape J w 5 total pos (Or.inr ⟨rfl,by omega⟩)
    have three : J.card=3 := by omega
    obtain ⟨P,hp,hp3,rest⟩ := heavy three
    have wp : w P=3 := by omega
    have sq := sum_erase_add J (fun S => w S*w S) hp
    have oth : (∑ S ∈ J.erase P, w S*w S) = (J.erase P).card := by
      simp only [sum_congr rfl (fun S (h : S ∈ J.erase P) => show w S*w S = 1 by rw [rest S h]),
        sum_const,Nat.nsmul_eq_mul,mul_one]
    rw [oth,card_erase_of_mem hp,three,wp] at sq
    have trade := row_defect_and_five A J a w P 3 D cols three hp wp rest (by change 36+D ≤ capSum; omega) (Or.inr rfl)
    change rows.card+D ≤ 4 ∧ rows.card ≤ 5 at trade
    apply finish three (by omega)
    intro x hx y hy ds
    by_contra no
    have pm := card_pos.mpr (show (miss x).Nonempty from ⟨y,mem_filter.mpr ⟨hy,ds,no⟩⟩)
    have lim := single_le_sum (s := M) (f := fun x => (miss x).card) (fun _ _ => Nat.zero_le _) hx
    change _ ≤ D at lim
    omega

/-- At order 22 and with at least fourteen open neighborhoods, every maximal
triangle-free graph of maximum degree exactly nine and at least 88 edges
can be made bipartite by deleting at most seventeen edges. -/
theorem maximal_degree_nine_types_from_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : 88 ≤ G.edgeFinset.card)
    (high : 0 < (univ.filter (fun x => G.degree x = 9)).card)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  obtain ⟨edges,seven⟩ := only_seven_from_88 G sat order cap mass high types bad
  exact bad (seven_nines_88 G sat order cap edges seven types)

/-- At maximum degree at most nine, the only remaining obstruction with
at least 88 edges and fourteen neighborhood types is an eight-regular graph. -/
theorem regular_obstruction_from_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : 88 ≤ G.edgeFinset.card)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    G.edgeFinset.card = 88 ∧ ∀ x, G.degree x = 8 := by
  classical
  have low (x) : G.degree x ≤ 8 := by
    by_contra! no
    have high := card_pos.mpr (show (univ.filter (fun x => G.degree x = 9)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,by have := cap x; omega⟩⟩)
    exact bad (maximal_degree_nine_types_from_88 G sat order cap mass high types)
  have tot := G.sum_degrees_eq_twice_card_edges
  have lim := sum_le_sum (s := univ) (fun x _ => low x)
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul] at lim
  have eq : G.edgeFinset.card=88 := by omega
  refine ⟨eq,?_⟩
  intro x
  by_contra ne
  have lt := sum_lt_sum (s := univ) (fun x _ => low x) ⟨x,mem_univ _,lt_of_le_of_ne (low x) ne⟩
  simp only [sum_const,card_univ,order,Nat.nsmul_eq_mul] at lt
  omega

/-- A maximum-degree vertex whose neighbors also have maximum degree has
a large twin class when its neighborhood is a maximum independent set. -/
theorem local_twin_class (ht : G.CliqueFree 3) {d : ℕ} (positive : 0 < d)
    (cap : ∀ x, G.degree x ≤ d)
    (alpha : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ d)
    (v : V) (dv : G.degree v = d) (clean : ∀ j ∈ G.neighborFinset v, G.degree j = d) :
    3*d ≤ Fintype.card V + (univ.filter (fun x => G.neighborFinset x = G.neighborFinset v)).card := by
  classical
  let N (x : V) := G.neighborFinset x
  let I := N v
  let F := univ.filter (fun x => ∀ j ∈ I, x ∈ N j)
  have size : I.card = d := (G.card_neighborFinset_eq_degree v).trans dv
  have ni : I.Nonempty := card_pos.mp (positive.trans_eq size.symm)
  have h := maximum_family G N I d (fun j hj => (G.card_neighborFinset_eq_degree j).trans (clean j hj))
    (fun j _ x hx y hy => neighbor_independent G ht j x y hx hy) alpha ni
  change 2*d ≤ (I.biUnion N).card + F.card at h
  have ub : I.biUnion N ⊆ Iᶜ := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun xv => neighbor_independent G ht v j x hj xv ((G.mem_neighborFinset _ _).mp xj)
  have twins : F ⊆ univ.filter (fun x => N x = N v) := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have sub : N v ⊆ N x := fun j jv =>
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hx).2 j jv)).symm
    exact (eq_of_subset_of_card_le sub (((G.card_neighborFinset_eq_degree x).le.trans (cap x)).trans_eq size.symm)).symm
  have n := card_le_card ub
  rw [card_compl,size] at n
  have z := card_le_card twins
  have dc := card_le_univ I
  rw [size] at dc
  change 3*d ≤ Fintype.card V + (univ.filter (fun x => N x=N v)).card
  omega

/-- In a positive-degree regular triangle-free graph whose neighborhoods are
maximum independent sets, every open-neighborhood class has size at least
three times the degree minus the order. -/
theorem regular_twin_class (ht : G.CliqueFree 3) (d : ℕ) (positive : 0 < d)
    (regular : ∀ x, G.degree x = d)
    (alpha : ∀ I, Independent G I → I.card ≤ d) (v : V) :
    3*d ≤ Fintype.card V + (univ.filter (fun x => G.neighborFinset x = G.neighborFinset v)).card := by
  exact local_twin_class G ht positive (fun x => (regular x).le) alpha v (regular v) (fun j _ => regular j)

/-- An eight-regular triangle-free graph on 22 vertices either has an
independent nine-set (whose cut leaves sixteen edges) or at most eleven
different open neighborhoods. -/
theorem regular_eight_types_cut (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (regular : ∀ x, G.degree x = 8) (types : 12 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 32 := by
  classical
  let N (x : V) := G.neighborFinset x
  let J := univ.image N
  by_contra bad
  have tot := G.sum_degrees_eq_twice_card_edges
  simp only [regular,sum_const,card_univ,order,Nat.nsmul_eq_mul] at tot
  have alpha (I : Finset V) (it : Independent G I) : I.card ≤ 8 := by
    have eq := independent_identity G I it
    simp only [regular,sum_const,Nat.nsmul_eq_mul] at eq
    have fail : 32 < lossOn G univ (fun x => decide (x ∈ I)) := by
      by_contra! h
      exact bad ⟨_,h⟩
    omega
  have two (S) (hs : S ∈ J) : 2 ≤ (univ.filter (fun x => N x = S)).card := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    have h := regular_twin_class G ht 8 (by decide) regular alpha v
    change 3*8 ≤ Fintype.card V + (univ.filter (fun x => N x=N v)).card at h
    omega
  have sum := sum_fiberwise_of_maps_to (s := univ) (t := J) (g := N) (fun x hx => mem_image_of_mem _ hx)
    (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_univ,order] at sum
  have lim := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul] at lim
  change 12 ≤ J.card at types
  omega

/-- At least 88 edges suffice for the seventeen-deletion cut throughout
the maximal 22-vertex layer of degree at most nine and at least fourteen
different open neighborhoods. -/
theorem maximal_types_from_88 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ x, G.degree x ≤ 9) (mass : 88 ≤ G.edgeFinset.card)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1:ℕ) else 0) ≤ 34 := by
  classical
  change ∃ c : V → Bool, lossOn G univ c ≤ 34
  by_contra bad
  obtain ⟨_,regular⟩ := regular_obstruction_from_88 G sat order cap mass types bad
  obtain ⟨c,h⟩ := regular_eight_types_cut G sat.prop order regular (by omega)
  exact bad ⟨c,h.trans (by decide)⟩

private noncomputable def rectangle (S T : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ T, arc G x y

omit [Fintype V] in
private theorem rectangle_symm (S T : Finset V) : rectangle G S T = rectangle G T S := by
  classical
  unfold rectangle
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [arc,G.adj_comm x y]

omit [Fintype V] in
private theorem rectangle_union (A B T : Finset V) (ab : Disjoint A B) :
    rectangle G (A ∪ B) T = rectangle G A T + rectangle G B T := by
  classical
  exact sum_union ab

private theorem duplicate_rectangle (A B : Finset V) (ab : Disjoint A B)
    (twins : ∀ x ∈ A, ∀ y ∈ A, G.neighborFinset x = G.neighborFinset y)
    (even : 2 ∣ A.card) (base : 4 ∣ rectangle G B B) : 4 ∣ rectangle G (A ∪ B) (A ∪ B) := by
  classical
  obtain ha|ha := A.eq_empty_or_nonempty
  · simpa [ha] using base
  obtain ⟨r,hr⟩ := ha
  have same (x) (hx : x ∈ A) (y) : arc G x y = arc G r y := by
    have e : G.Adj x y ↔ G.Adj r y := by
      rw [← G.mem_neighborFinset,← G.mem_neighborFinset,twins x hx r hr]
    simp only [arc,if_congr e rfl rfl]
  have no (x) (hx : x ∈ A) (y) (hy : y ∈ A) : arc G x y = 0 := by
    have e := twins x hx y hy
    have n : ¬ G.Adj x y := by rw [← G.mem_neighborFinset,e]; simp
    simp [arc,n]
  have zero : rectangle G A A = 0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => no x hx y hy
  have cross : rectangle G A B = A.card * (∑ y ∈ B, arc G r y) := by
    unfold rectangle
    rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y _ => same x hx y)),sum_const,Nat.nsmul_eq_mul]
  rw [rectangle_union G _ _ _ ab,rectangle_symm G A (A ∪ B),rectangle_union G _ _ _ ab,
    rectangle_symm G B (A ∪ B),rectangle_union G _ _ _ ab,rectangle_symm G B A,zero,zero_add,cross]
  obtain ⟨k,hk⟩ := even
  obtain ⟨m,hm⟩ := base
  exact ⟨k*(∑ y ∈ B, arc G r y)+m, by rw [hk,hm]; simp only [Nat.mul_assoc,Nat.mul_add]; omega⟩

/-- If at least k twin classes of size at least two partition 2k+1 vertices,
they span an even number of edges. All except one class have even size. -/
private theorem odd_twin_rectangle (X : Finset V) (k : ℕ) (size : X.card = 2*k+1)
    (types : k ≤ (X.image (fun v => G.neighborFinset v)).card)
    (twins : ∀ t ∈ X.image (fun v => G.neighborFinset v),
      2 ≤ (X.filter (fun x => G.neighborFinset x = t)).card) : 4 ∣ rectangle G X X := by
  classical
  let N (x : V) := G.neighborFinset x
  let J := X.image N
  let F (t : Finset V) := X.filter (fun x => N x=t)
  let w (t : Finset V) := (F t).card
  change k ≤ J.card at types
  change ∀ t ∈ J, 2 ≤ w t at twins
  have total := sum_fiberwise_of_maps_to (s := X) (t := J) (g := N)
    (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,size] at total
  change ∑ t ∈ J, w t = 2*k+1 at total
  have big : ∃ s ∈ J, 3 ≤ w s := by
    by_contra! no
    have all2 (t) (ht : t ∈ J) : w t = 2 := by have := twins t ht; have := no t ht; omega
    rw [sum_congr rfl all2,sum_const,Nat.nsmul_eq_mul] at total
    omega
  obtain ⟨s,hs,ws⟩ := big
  let P := J.erase s
  have pair (t) (ht : t ∈ P) : w t = 2 := by
    have tj := (mem_erase.mp ht).2
    have wt := twins t tj
    have count := sum_le_sum (s := P.erase t) (fun u hu => twins u ((mem_erase.mp ((mem_erase.mp hu).2)).2))
    simp only [sum_const,Nat.nsmul_eq_mul] at count
    have cs := card_erase_add_one hs
    have ct := card_erase_add_one ht
    have rs := sum_erase_add (s := J) w hs
    have rt := sum_erase_add (s := P) w ht
    change P.card+1=J.card at cs
    change (∑ u ∈ P, w u)+w s=∑ u ∈ J, w u at rs
    omega
  have same (t) (x) (hx : x ∈ F t) (y) (hy : y ∈ F t) : N x = N y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let subsetFor (K : Finset (Finset V)) := (insert s K).biUnion F
  have inductiveBound (K : Finset (Finset V)) (sub : K ⊆ P) :
      4 ∣ rectangle G (subsetFor K) (subsetFor K) := by
    induction K using Finset.induction_on with
    | empty =>
        have no (x) (hx : x ∈ F s) (y) (hy : y ∈ F s) : arc G x y = 0 := by
          have e := same s x hx y hy
          have na : ¬ G.Adj x y := by rw [← G.mem_neighborFinset,show G.neighborFinset x=G.neighborFinset y from e]; simp
          simp [arc,na]
        have z : rectangle G (F s) (F s)=0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => no x hx y hy
        simp [subsetFor,z]
    | @insert t K fresh ih =>
        have tp := sub (mem_insert_self _ _)
        have ts := (mem_erase.mp tp).1
        have small : K ⊆ P := fun x hx => sub (mem_insert_of_mem hx)
        have sep : Disjoint (F t) (subsetFor K) := by
          apply Finset.disjoint_left.mpr
          intro x xt h
          obtain ⟨u,hu,xu⟩ := mem_biUnion.mp h
          have e : t = u := (mem_filter.mp xt).2.symm.trans (mem_filter.mp xu).2
          subst u
          exact (mem_insert.mp hu).elim ts fresh
        have step := duplicate_rectangle G (F t) (subsetFor K) sep (same t)
          (show 2 ∣ (F t).card by change 2 ∣ w t; rw [pair t tp]) (ih small)
        rwa [show subsetFor (insert t K) = F t ∪ subsetFor K by
          simp only [subsetFor,biUnion_insert]; exact union_left_comm _ _ _]
  have eq : subsetFor P = X := by
    have ins : insert s P = J := insert_erase hs
    ext x
    simp only [subsetFor,ins,mem_biUnion]
    exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,fun hx =>
      ⟨N x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  simpa [eq] using inductiveBound P (Subset.rfl)

/-- If all deficient vertices form one twin class, the two possible
degree profiles at 87 edges give the same parity contradiction. -/
private theorem deficient_fiber_cut (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (L : Finset V) (l : V) (hl : l ∈ L) (D : Finset V)
    (common : ∀ x ∈ L, G.neighborFinset x = D)
    (profile : (L.card=1 ∧ D.card=6) ∨ (L.card=2 ∧ D.card=7))
    (others : ∀ x ∉ L, G.degree x=8) : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  let N (x : V) := G.neighborFinset x
  let U := L ∪ D
  let X := Uᶜ
  let k := 8-L.card
  have low (x) (hx : x ∈ L) : G.degree x = D.card :=
    (G.card_neighborFinset_eq_degree x).symm.trans (congrArg Finset.card (common x hx))
  have ld : Disjoint L D := Finset.disjoint_left.mpr fun x hx xd => by
    have xx := (common x hx).symm ▸ xd
    exact (G.loopless.irrefl x) ((G.mem_neighborFinset _ _).mp xx)
  have off {x} (hx : x ∈ X) : x ∉ L := fun h => (mem_compl.mp hx) (mem_union_left _ h)
  have clean {x} (hx : x ∈ X) {j} (hj : j ∈ N x) : j ∉ L := by
    intro jl
    have m : x ∈ G.neighborFinset j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hj).symm
    exact (mem_compl.mp hx) (mem_union_right _ (common j jl ▸ m))
  have unionAll : X ∪ U = univ := by ext x; simp [X]; exact em' _
  have sep : Disjoint X U := disjoint_compl_left
  have us : U.card = L.card + D.card := card_union_of_disjoint ld
  have xs : X.card=2*k+1 := by
    rw [show X.card = 22-U.card by simp [X,card_compl,order],us]
    rcases profile with ⟨a,b⟩|⟨a,b⟩ <;> simp [k,a,b]
  have cap (x) : G.degree x ≤ 8 := by
    by_cases h : x ∈ L
    · rw [low x h]; rcases profile with h|h <;> omega
    · exact (others x h).le
  let δ (x : V) := 8-G.degree x
  have budget : ∑ x, δ x = 2 := by
    have eq (x) : δ x = if x ∈ L then 8-D.card else 0 := by
      by_cases h : x ∈ L <;> simp [δ,h,low,others]
    rw [sum_congr rfl (fun x _ => eq x)]
    simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul]
    rcases profile with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  have balance (I : Finset V) : (∑ x ∈ I, δ x) + (∑ x ∈ I, G.degree x) = I.card*8 := by
    have h := sum_congr (s₁ := I) rfl (fun x _ =>
      show δ x + G.degree x = 8 from Nat.sub_add_cancel (cap x))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have mass := balance univ
  rw [G.sum_degrees_eq_twice_card_edges,budget,card_univ,order] at mass
  by_contra bad
  have alpha (I : Finset V) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ 8 := by
    have cut := independent_identity G I ind
    have no : 34 < lossOn G univ (fun x => decide (x ∈ I)) := by
      by_contra! h; exact bad ⟨_,h⟩
    have h := balance I
    have b : (∑ x ∈ I, δ x) ≤ 2 := (sum_le_sum_of_subset (subset_univ I)).trans_eq budget
    omega
  have close {v x} (hv : v ∈ X) (e : N x=N v) : x ∈ X := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with xl|xd
    · have dEq := (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card e).trans (G.card_neighborFinset_eq_degree v))
      rw [low x xl,others v (off hv)] at dEq
      rcases profile with p|p <;> omega
    · have m : x ∈ G.neighborFinset l := (common l hl).symm ▸ xd
      have lx : l ∈ N x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm
      exact clean hv (e ▸ lx) hl
  have twins (t) (hty : t ∈ X.image N) : 2 ≤ (X.filter (fun x => N x=t)).card := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hty
    have b := local_twin_class G ht (by decide : 0 < 8) cap alpha v (others v (off hv))
      (fun _ hj => others _ (clean hv hj))
    rw [order] at b
    have sub : univ.filter (fun x => N x = N v) ⊆ X.filter (fun x => N x = N v) := by
      intro x h
      exact mem_filter.mpr ⟨close hv (mem_filter.mp h).2,(mem_filter.mp h).2⟩
    have z := card_le_card sub
    change 3*8 ≤ 22 + (univ.filter (fun x => N x=N v)).card at b
    omega
  have many : k ≤ (X.image N).card := by
    change 14 ≤ (univ.image N).card at types
    rw [← unionAll,image_union] at types
    have h := card_union_le (X.image N) (U.image N)
    have sub : U.image N ⊆ insert D (D.image N) := by
      intro t tm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp tm
      rcases mem_union.mp hx with xl|xd
      · exact mem_insert.mpr (Or.inl (common x xl))
      · exact mem_insert_of_mem (mem_image_of_mem _ xd)
    have b := card_le_card sub
    have c := card_insert_le D (D.image N)
    have m := card_image_le (s := D) (f := N)
    unfold k
    rcases profile with p|p <;> omega
  have four := odd_twin_rectangle G X k xs many twins
  have rowD (x) (hx : x ∈ D) : ∑ y ∈ X, arc G x y = k := by
    have lx : x ∈ G.neighborFinset l := (common l hl).symm ▸ hx
    have sub : L ⊆ N x := by
      intro y yl
      have xy : x ∈ G.neighborFinset y := (common y yl).symm ▸ hx
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xy).symm
    have e : X.filter (G.Adj x) = N x \ L := by
      ext y
      simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨yx,xy⟩
        exact ⟨(G.mem_neighborFinset _ _).mpr xy,off yx⟩
      · rintro ⟨xy,yl⟩
        refine ⟨mem_compl.mpr (fun h => ?_),(G.mem_neighborFinset _ _).mp xy⟩
        rcases mem_union.mp h with a|yd
        · exact yl a
        · exact neighbor_independent G ht l x y lx ((common l hl).symm ▸ yd) ((G.mem_neighborFinset _ _).mp xy)
    have nx : (N x).card = 8 := (G.card_neighborFinset_eq_degree _).trans
      (others x (fun xl => Finset.disjoint_left.mp ld xl hx))
    simp only [arc,sum_boole,Nat.cast_id,e,card_sdiff_of_subset sub,nx,k]
  have rowLow (x) (hx : x ∈ L) : ∑ y ∈ X, arc G x y = 0 := by
    apply sum_eq_zero
    intro y hy
    have no : ¬ G.Adj x y := fun xy => clean hy ((G.mem_neighborFinset _ _).mpr xy.symm) hx
    simp [arc,no]
  have ux : rectangle G U X = 42 := by
    rw [show U=L ∪ D from rfl,rectangle_union G _ _ _ ld]
    change (∑ x ∈ L, ∑ y ∈ X, arc G x y) + (∑ x ∈ D, ∑ y ∈ X, arc G x y) = 42
    rw [sum_eq_zero rowLow,zero_add,sum_congr rfl rowD,sum_const,Nat.nsmul_eq_mul]
    rcases profile with ⟨a,b⟩|⟨a,b⟩ <;> simp [k,a,b]
  have full : rectangle G univ X = X.card * 8 := by
    rw [rectangle_symm]
    simp only [rectangle,arc_sum,sum_congr rfl (fun x hx => others x (off hx)),sum_const,Nat.nsmul_eq_mul]
  rw [← unionAll,rectangle_union G _ _ _ sep,ux,xs] at full
  unfold k at full
  rcases profile with p|p <;> omega

/-- On 22 vertices a triangle-free graph with degree sequence 6,8,...,8
and fourteen or more different open neighborhoods admits a seventeen-edge cut. -/
theorem single_six_cut (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (l : V) (dl : G.degree l = 6) (others : ∀ x, x ≠ l → G.degree x = 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  exact deficient_fiber_cut G ht order types {l} l (mem_singleton_self _) (G.neighborFinset l)
    (fun x hx => by rw [mem_singleton.mp hx])
    (Or.inl ⟨card_singleton _,(G.card_neighborFinset_eq_degree _).trans dl⟩)
    (fun x hx => others x (fun e => hx (mem_singleton.mpr e)))

/-- When the two degree-seven vertices share their open neighborhood,
the seventeen-edge cut exists. All twenty other vertices have degree eight. -/
theorem twin_sevens_cut (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card)
    (a b : V) (ab : a ≠ b) (da : G.degree a = 7) (twins : G.neighborFinset a=G.neighborFinset b)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  exact deficient_fiber_cut G ht order types {a,b} a (mem_insert_self _ _) (G.neighborFinset a)
    (fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ rfl) (fun h => mem_singleton.mp h ▸ twins.symm))
    (Or.inr ⟨card_pair ab,(G.card_neighborFinset_eq_degree _).trans da⟩)
    (fun x hx => others x (fun e => hx (mem_insert.mpr (Or.inl e)))
      (fun e => hx (mem_insert_of_mem (mem_singleton.mpr e))))

#print axioms local_twin_class
#print axioms single_six_cut
#print axioms twin_sevens_cut

/-- With 87 edges and degree at most eight, the only degree sequence still
compatible with a counterexample has two sevens and twenty eights. -/
theorem cap_eight_at_87 (ht : G.CliqueFree 3) (order : Fintype.card V = 22)
    (mass : G.edgeFinset.card = 87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ c : V → Bool, lossOn G univ c ≤ 34) ∨
      (∃ a b : V, a ≠ b ∧ G.degree a = 7 ∧ G.degree b = 7 ∧
        G.neighborFinset a ≠ G.neighborFinset b ∧ ∀ x, x ≠ a → x ≠ b → G.degree x = 8) := by
  classical
  by_cases cut : ∃ c : V → Bool, lossOn G univ c ≤ 34
  · exact Or.inl cut
  right
  let δ (x : V) := 8-G.degree x
  have sum := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ =>
    show δ x + G.degree x = 8 from Nat.sub_add_cancel (cap x))
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at sum
  have total : ∑ x, δ x=2 := by omega
  have small (v) : δ v ≤ 2 := (single_le_sum (f := δ) (fun x _ => Nat.zero_le _) (mem_univ v)).trans_eq total
  have one (v) : δ v ≤ 1 := by
    by_contra! two
    have dv : G.degree v = 6 := by have := small v; have := cap v; unfold δ at *; omega
    have rest := sum_erase_add (s := univ) δ (mem_univ v)
    have zero : ∑ x ∈ univ.erase v, δ x = 0 := by omega
    have others (x) (ne : x ≠ v) : G.degree x = 8 := by
      have b := single_le_sum (f := δ) (fun x _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ x⟩)
      have c := cap x
      rw [zero] at b
      unfold δ at b
      omega
    exact cut (single_six_cut G ht order v dv others types)
  have cases' (x) : G.degree x=7 ∨ G.degree x=8 := by have := one x; have := cap x; unfold δ at *; omega
  have val (x) : δ x = if G.degree x=7 then 1 else 0 := by rcases cases' x with h|h <;> simp [δ,h]
  have count : (univ.filter (fun x => G.degree x=7)).card = 2 := by
    simpa only [sum_congr rfl (fun x _ => val x),sum_boole,Nat.cast_id] using total
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp count
  have both (x) : G.degree x=7 ↔ x=a ∨ x=b := by
    calc
      G.degree x=7 ↔ x ∈ univ.filter (fun y => G.degree y=7) := by simp
      _ ↔ x=a ∨ x=b := by rw [pair]; simp
  have da := (both a).mpr (Or.inl rfl)
  have db := (both b).mpr (Or.inr rfl)
  have rest (x) (xa : x ≠ a) (xb : x ≠ b) : G.degree x=8 :=
    (cases' x).resolve_left (fun h => ((both x).mp h).elim xa xb)
  exact ⟨a,b,ab,da,db,fun eq => cut (twin_sevens_cut G ht order types a b ab da eq rest),rest⟩

#print axioms cap_eight_at_87

omit [Fintype V] in
/-- Vertices of an independent remainder can choose their cheaper colors separately. -/
private theorem finish_independent (S T : Finset V) (sep : Disjoint S T)
    (ind : Independent G T) (c : V → Bool) :
    ∃ f : V → Bool, (∀ x ∈ S, f x=c x) ∧ lossOn G (S ∪ T) f ≤
      lossOn G S c + 2*∑ v ∈ T, min (hits G S c v true) (hits G S c v false) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simp⟩
  | @insert t T fresh ih =>
    have st := sep.mono_right (subset_insert t T)
    obtain ⟨f,keep,lower⟩ := ih st (fun x hx y hy => ind x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    have outside : t ∉ S ∪ T := fun h => (mem_union.mp h).elim
      (fun a => Finset.disjoint_left.mp sep a (mem_insert_self _ _)) fresh
    have row (b : Bool) : hits G (S ∪ T) f t b = hits G S c t b := by
      unfold hits
      rw [sum_union st, sum_eq_zero (s := T) (fun x hx => by
        simp [ind t (mem_insert_self _ _) x (mem_insert_of_mem hx)]),add_zero]
      exact sum_congr rfl fun x hx => by rw [keep x hx]
    obtain ⟨b,hb⟩ : ∃ b, hits G S c t b=min (hits G S c t true) (hits G S c t false) := by
      by_cases h : hits G S c t true ≤ hits G S c t false
      · exact ⟨true,(min_eq_left h).symm⟩
      · exact ⟨false,(min_eq_right (by omega)).symm⟩
    refine ⟨Function.update f t b,fun x hx => ?_,?_⟩
    · rw [Function.update_of_ne (fun (e : x=t) => outside (mem_union_left _ (e ▸ hx))),keep x hx]
    · rw [union_insert,insert_loss G _ _ _ outside,sum_insert fresh,row,hb]
      omega

private theorem overlap_trial (A B C : Finset V) (a p : V) (ha : a ∈ A)
    (sep : Disjoint A B) (ia : Independent G A) (ib : Independent G B) (ic : Independent G C)
    (split : C = (A ∪ B)ᶜ) (na : G.neighborFinset a = insert p C)
    (degree : ∀ t ∈ C, G.degree t=8) :
    ∃ f : V → Bool, lossOn G univ f ≤ 2+2*∑ t ∈ C,
      min ((G.neighborFinset t ∩ A).card-1) (9-(G.neighborFinset t ∩ A).card) := by
  classical
  let W := A ∪ B
  let S := W.erase a
  let c (v : V) : Bool := decide (v ∈ A)
  let f := Function.update c a false
  have wa : a ∈ W := mem_union_left _ ha
  have dis : Disjoint W C := by rw [split]; exact disjoint_compl_right
  have unionAll : W ∪ C = univ := by rw [split]; exact union_compl _
  have proper : lossOn G S c = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    rcases mem_union.mp ((mem_erase.mp hx).2) with ax|bx <;>
      rcases mem_union.mp ((mem_erase.mp hy).2) with ay|by'
    · simp [mono,ia x ax y ay]
    · simp [mono,c,ax,show y ∉ A from fun h => Finset.disjoint_left.mp sep h by']
    · simp [mono,c,ay,show x ∉ A from fun h => Finset.disjoint_left.mp sep h bx]
    · simp [mono,ib x bx y by']
  have base : lossOn G W f ≤ 2 := by
    have one : hits G S c a false ≤ 1 := by
      unfold hits; rw [sum_boole]
      have sub : S.filter (fun y => G.Adj a y ∧ false = c y) ⊆ {p} := by
        intro y hy
        have ny := (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
        rw [na] at ny
        rcases mem_insert.mp ny with e|cy
        · exact mem_singleton.mpr e
        · exact False.elim (Finset.disjoint_left.mp dis (mem_erase.mp (mem_filter.mp hy).1).2 cy)
      simpa using card_le_card sub
    have e := insert_loss G S c a (notMem_erase _ _) false
    rw [show insert a S=W from insert_erase wa,proper] at e
    change lossOn G W (Function.update c a false) ≤ 2
    omega
  have rows (t) (tc : t ∈ C) :
      hits G W f t true = (G.neighborFinset t ∩ A).card-1 ∧
      hits G W f t false = 9-(G.neighborFinset t ∩ A).card := by
    let N := G.neighborFinset t
    have inside : N ⊆ W := by
      intro y yh
      by_contra no
      have cy : y ∈ C := by rw [split]; exact mem_compl.mpr no
      exact ic t tc y cy ((G.mem_neighborFinset _ _).mp yh)
    have at' : a ∈ N := by
      have n : t ∈ G.neighborFinset a := na ▸ mem_insert_of_mem tc
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp n).symm
    have ff (y) : f y=true ↔ y ∈ A ∧ y ≠ a := by
      by_cases e : y=a
      · subst y; simp [f]
      · simp [f,c,e]
    have pos : W.filter (fun y => G.Adj t y ∧ true = f y) = (N ∩ A).erase a := by
      ext y
      simp only [mem_filter,mem_erase,mem_inter]
      constructor
      · rintro ⟨_,adj,col⟩; exact ⟨((ff y).mp col.symm).2,(G.mem_neighborFinset _ _).mpr adj,((ff y).mp col.symm).1⟩
      · rintro ⟨ne,ny,ay⟩; exact ⟨inside ny,(G.mem_neighborFinset _ _).mp ny,((ff y).mpr ⟨ay,ne⟩).symm⟩
    have pr : hits G W f t true = (N ∩ A).card-1 := by
      simp only [hits,sum_boole,Nat.cast_id,pos,card_erase_of_mem (mem_inter.mpr ⟨at',ha⟩)]
    have tot : hits G W f t true + hits G W f t false = 8 := by
      unfold hits; rw [← sum_add_distrib]
      have each (y) : ((if G.Adj t y ∧ true=f y then (1:ℕ) else 0) +
          (if G.Adj t y ∧ false=f y then 1 else 0)) = if G.Adj t y then 1 else 0 := by
        cases f y <;> by_cases e : G.Adj t y <;> simp [e]
      rw [sum_congr rfl (fun y _ => each y),sum_boole]
      have eq : W.filter (G.Adj t)=N := by ext y; exact ⟨fun h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨inside h,(G.mem_neighborFinset _ _).mp h⟩⟩
      rw [eq]; exact (G.card_neighborFinset_eq_degree _).trans (degree t tc)
    have nz := card_pos.mpr (show (N ∩ A).Nonempty from ⟨a,mem_inter.mpr ⟨at',ha⟩⟩)
    exact ⟨pr,by change hits G W f t false=9-(N ∩ A).card; omega⟩
  obtain ⟨g,_,hg⟩ := finish_independent G W C dis ic f
  rw [unionAll,sum_congr rfl (fun t tc => congrArg₂ min (rows t tc).1 (rows t tc).2)] at hg
  exact ⟨g,by omega⟩

private theorem overlap_pure (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (a b p q : V) (A B C : Finset V) (aA : a ∈ A) (bB : b ∈ B)
    (qA : q ∈ A) (qa : q ≠ a)
    (Aeq : A=G.neighborFinset p) (Beq : B=G.neighborFinset q)
    (asize : A.card=8) (sep : Disjoint A B) (rest : C = (A ∪ B)ᶜ)
    (na : G.neighborFinset a = insert p C) (nb : G.neighborFinset b = insert q C)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (alpha : ∀ I, Independent G I → I.card ≤ 8) :
    ∃ t ∈ C, (G.neighborFinset t ∩ A).card=1 := by
  classical
  let N (v : V) := G.neighborFinset v
  let J := A.erase a
  let F := univ.filter (fun x => ∀ j ∈ J, x ∈ N j)
  have nn {v w : V} : v ∈ N w ↔ w ∈ N v := by simp [N,G.adj_comm]
  have ia : Independent G A := by rw [Aeq]; exact fun x hx y hy => neighbor_independent G ht p x y hx hy
  have ib : Independent G B := by rw [Beq]; exact fun x hx y hy => neighbor_independent G ht q x y hx hy
  have jsize : J.card=7 := by simp [J,card_erase_of_mem aA,asize]
  have qj : q ∈ J := mem_erase.mpr ⟨qa,qA⟩
  have h := maximum_family G N J 8 (fun j hj => (G.card_neighborFinset_eq_degree _).trans
    (others j (mem_erase.mp hj).1 (fun e => Finset.disjoint_left.mp sep (e ▸ (mem_erase.mp hj).2) bB)))
    (fun j _ x hx y hy => neighbor_independent G ht j x y hx hy) alpha ⟨q,qj⟩
  change 16 ≤ (J.biUnion N).card + F.card at h
  have sub : J.biUnion N ⊆ Aᶜ := by
    intro x hx; obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (fun ax => ia j (mem_erase.mp hj).2 x ax ((G.mem_neighborFinset _ _).mp hx))
  have c := card_le_card sub
  rw [card_compl,order,asize] at c
  have two : 2 ≤ F.card := by omega
  obtain ⟨x,xf,xp⟩ : ∃ x ∈ F, x ≠ p := by
    by_contra! no
    have v := card_le_card (show F ⊆ {p} from fun x hx => mem_singleton.mpr (no x hx))
    rw [card_singleton] at v; omega
  have common : J ⊆ N x := fun j hj => nn.mp ((mem_filter.mp xf).2 j hj)
  have xb : x ∈ B := Beq ▸ ((mem_filter.mp xf).2 q qj)
  have xa : x ≠ a := fun eq => Finset.disjoint_left.mp sep aA (eq ▸ xb)
  have xc : x ∉ C := fun cx => (mem_compl.mp (rest ▸ cx)) (mem_union_right _ xb)
  have xnb : x ≠ b := by
    intro e
    have le : J ⊆ {q} := by
      intro j hj
      have t : j ∈ G.neighborFinset b := e ▸ common hj
      rcases mem_insert.mp (nb ▸ t) with eq|jc
      · exact mem_singleton.mpr eq
      · exact False.elim ((mem_compl.mp (rest ▸ jc)) (mem_union_left _ (mem_erase.mp hj).2))
    have u := card_le_card le; rw [card_singleton,jsize] at u; omega
  have full : (N x).card=8 := (G.card_neighborFinset_eq_degree _).trans (others x xa xnb)
  have extra : (N x \ J).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset common,full,jsize]; decide)
  obtain ⟨t,tx⟩ := extra
  obtain ⟨tn,tj⟩ := mem_sdiff.mp tx
  have ta : t ≠ a := by
    intro e
    have n : x ∈ G.neighborFinset a := nn.mp (e ▸ tn)
    exact (mem_insert.mp (na ▸ n)).elim xp xc
  have tc : t ∈ C := by
    rw [rest]
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with aa|bb
    · exact tj (mem_erase.mpr ⟨ta,aa⟩)
    · exact ib x xb t bb ((G.mem_neighborFinset _ _).mp tn)
  refine ⟨t,tc,?_⟩
  have eq : N t ∩ A={a} := by
    ext y
    constructor
    · intro hy
      obtain ⟨yn,ya⟩ := mem_inter.mp hy
      by_contra ne
      have yj : y ∈ J := mem_erase.mpr ⟨fun e => ne (mem_singleton.mpr e),ya⟩
      exact neighbor_independent G ht x t y tn (common yj) ((G.mem_neighborFinset _ _).mp yn)
    · intro hy
      obtain rfl := mem_singleton.mp hy
      exact mem_inter.mpr ⟨nn.mp (show t ∈ G.neighborFinset y from na ▸ mem_insert_of_mem tc),aA⟩
  change (N t ∩ A).card=1
  rw [eq,card_singleton]

private theorem overlap_average (A B C : Finset V) (sep : Disjoint A B)
    (ic : Independent G C) (rest : C=(A ∪ B)ᶜ) (cs : C.card=6)
    (deg : ∀ t ∈ C, G.degree t=8) (s : V) (sc : s ∈ C)
    (pure : (G.neighborFinset s ∩ A).card=1)
    (first : ∃ f : V → Bool, lossOn G univ f ≤ 2+2*∑ t ∈ C,
      min ((G.neighborFinset t ∩ A).card-1) (9-(G.neighborFinset t ∩ A).card))
    (second : ∃ f : V → Bool, lossOn G univ f ≤ 2+2*∑ t ∈ C,
      min ((G.neighborFinset t ∩ B).card-1) (9-(G.neighborFinset t ∩ B).card)) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  let w (K : Finset V) (v : V) := min ((G.neighborFinset v ∩ K).card-1) (9-(G.neighborFinset v ∩ K).card)
  have sides (t) (tc : t ∈ C) : (G.neighborFinset t ∩ A).card+(G.neighborFinset t ∩ B).card=8 := by
    let N := G.neighborFinset t
    have eq : (N ∩ A) ∪ (N ∩ B)=N := by
      rw [← inter_union_distrib_left]
      apply inter_eq_left.mpr
      intro y ny
      by_contra no
      exact ic t tc y (rest ▸ mem_compl.mpr no) ((G.mem_neighborFinset _ _).mp ny)
    have u := card_union_of_disjoint (sep.mono (inter_subset_right (s₁ := N)) (inter_subset_right (s₁ := N)))
    rw [eq] at u
    exact u.symm.trans ((G.card_neighborFinset_eq_degree _).trans (deg t tc))
  have small (t) (hc : t ∈ C) : w A t+w B t ≤ 6 := by have := sides t hc; unfold w; omega
  have one : w A s+w B s ≤ 2 := by have := sides s sc; unfold w; omega
  have sum := sum_le_sum (s := C.erase s) (fun t ht => small t (mem_erase.mp ht).2)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem sc,cs] at sum
  have h := sum_erase_add (s := C) (fun t => w A t+w B t) sc
  simp only [sum_add_distrib] at h sum
  obtain ⟨f,hf⟩ := first
  obtain ⟨g,hg⟩ := second
  change lossOn G univ f ≤ 2+2*∑ t ∈ C, w A t at hf
  change lossOn G univ g ≤ 2+2*∑ t ∈ C, w B t at hg
  by_cases ok : lossOn G univ f ≤ 34
  · exact ⟨f,ok⟩
  · exact ⟨g,by omega⟩

/-- If the two degree-seven vertices have six common neighbors, a maximal
triangle-free graph on 22 vertices with all other degrees eight meets the
seventeen-edge bound. -/
theorem six_common_sevens_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (a b : V) (da : G.degree a=7) (db : G.degree b=7)
    (others : ∀ x, x ≠ a → x ≠ b → G.degree x=8)
    (six : (G.neighborFinset a ∩ G.neighborFinset b).card=6) :
    ∃ f : V → Bool, lossOn G univ f ≤ 34 := by
  classical
  let N (v : V) := G.neighborFinset v
  let C := N a ∩ N b
  change C.card=6 at six
  have csA : C ⊆ N a := inter_subset_left
  have csB : C ⊆ N b := inter_subset_right
  have sa : (N a).card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have sb : (N b).card=7 := (G.card_neighborFinset_eq_degree _).trans db
  have exclusive (v) (sv : (N v).card=7) (sub : C ⊆ N v) :
      ∃ p, p ∉ C ∧ N v=insert p C := by
    have one : (N v \ C).card=1 := by rw [card_sdiff_of_subset sub,sv,six]
    obtain ⟨p,hp⟩ := card_eq_one.mp one
    have pm : p ∈ N v \ C := hp ▸ mem_singleton_self _
    refine ⟨p,(mem_sdiff.mp pm).2,?_⟩
    ext x
    constructor
    · intro xv
      by_cases xc : x ∈ C
      · exact mem_insert_of_mem xc
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨xv,xc⟩)))
    · intro xm; exact (mem_insert.mp xm).elim (fun e => e ▸ (mem_sdiff.mp pm).1) (fun xc => sub xc)
  obtain ⟨p,pc,na⟩ := exclusive a sa csA
  obtain ⟨q,qc,nb⟩ := exclusive b sb csB
  have pa : p ∈ N a := na ▸ mem_insert_self _ _
  have qb : q ∈ N b := nb ▸ mem_insert_self _ _
  obtain ⟨u,uc⟩ := card_pos.mp (show 0<C.card by omega)
  have nab : ¬ G.Adj a b := by
    have ua := ((G.mem_neighborFinset _ _).mp (csA uc)).symm
    have ub := ((G.mem_neighborFinset _ _).mp (csB uc)).symm
    exact neighbor_independent G sat.prop u a b ((G.mem_neighborFinset _ _).mpr ua) ((G.mem_neighborFinset _ _).mpr ub)
  have pna : p ≠ a := ((G.mem_neighborFinset _ _).mp pa).ne.symm
  have pnb : p ≠ b := fun e => nab (e ▸ (G.mem_neighborFinset _ _).mp pa)
  have qnb : q ≠ b := ((G.mem_neighborFinset _ _).mp qb).ne.symm
  have qna : q ≠ a := fun e => nab (e ▸ ((G.mem_neighborFinset _ _).mp qb).symm)
  have pnotb : ¬ G.Adj p b := fun h => pc (mem_inter.mpr ⟨pa,(G.mem_neighborFinset _ _).mpr h.symm⟩)
  obtain ⟨s,ip,ib,cp,cb⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat pnb pnotb
  have one : s.card=1 := by have v := cp.2; rw [card_insert_of_notMem ip] at v; omega
  obtain ⟨w,rfl⟩ := card_eq_one.mp one
  have pw : G.Adj p w := cp.1 (by simp) (by simp) (by simpa using ip)
  have bw : G.Adj b w := cb.1 (by simp) (by simp) (by simpa using ib)
  have pq : G.Adj p q := by
    have m := (G.mem_neighborFinset _ _).mpr bw
    change w ∈ N b at m
    rcases mem_insert.mp (nb ▸ m) with e|wc
    · exact e ▸ pw
    · exact False.elim (neighbor_independent G sat.prop a p w pa (csA wc) pw)
  let A := N p
  let B := N q
  have aA : a ∈ A := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp pa).symm
  have bB : b ∈ B := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp qb).symm
  have qA : q ∈ A := (G.mem_neighborFinset _ _).mpr pq
  have sep : Disjoint A B := Finset.disjoint_left.mpr fun x xa xb =>
    neighbor_independent G sat.prop p q x qA xa ((G.mem_neighborFinset _ _).mp xb)
  have ia : Independent G A := fun x hx y hy => neighbor_independent G sat.prop p x y hx hy
  have iB : Independent G B := fun x hx y hy => neighbor_independent G sat.prop q x y hx hy
  have ic : Independent G C := fun x hx y hy => neighbor_independent G sat.prop a x y (csA hx) (csA hy)
  have asize : A.card=8 := (G.card_neighborFinset_eq_degree _).trans (others p pna pnb)
  have bsize : B.card=8 := (G.card_neighborFinset_eq_degree _).trans (others q qna qnb)
  have split : C=(A ∪ B)ᶜ := by
    apply eq_of_subset_of_card_le
    · intro x xc; apply mem_compl.mpr
      intro m
      rcases mem_union.mp m with ap|bq
      · exact neighbor_independent G sat.prop a p x pa (csA xc) ((G.mem_neighborFinset _ _).mp ap)
      · exact neighbor_independent G sat.prop b q x qb (csB xc) ((G.mem_neighborFinset _ _).mp bq)
    · rw [card_compl,card_union_of_disjoint sep,order,asize,bsize,six]
  have high (t) (tc : t ∈ C) : G.degree t=8 := others t
    ((G.mem_neighborFinset _ _).mp (csA tc)).ne.symm
    ((G.mem_neighborFinset _ _).mp (csB tc)).ne.symm
  by_contra bad
  have cap (v) : G.degree v ≤ 8 := by
    by_cases va : v=a
    · rw [va,da]; decide
    by_cases vb : v=b
    · rw [vb,db]; decide
    exact (others v va vb).le
  let δ (v : V) := 8-G.degree v
  have balance (I : Finset V) : (∑ v ∈ I, δ v)+(∑ v ∈ I, G.degree v)=I.card*8 := by
    have h := sum_congr (s₁ := I) rfl (fun v _ => show δ v+G.degree v=8 from Nat.sub_add_cancel (cap v))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have tot := balance univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at tot
  have alpha (I : Finset V) (iI : Independent G I) : I.card ≤ 8 := by
    have h := independent_identity G I iI
    change lossOn G univ (fun x => decide (x ∈ I)) + 2 * ∑ x ∈ I, G.degree x = 2 * G.edgeFinset.card at h
    rw [mass] at h
    have no : 34 < lossOn G univ (fun x => decide (x ∈ I)) := by by_contra! e; exact bad ⟨_,e⟩
    have d := balance I
    have lo := sum_le_sum_of_subset (f := δ) (subset_univ I)
    omega
  obtain ⟨t,tc,pure⟩ := overlap_pure G sat.prop order a b p q A B C aA bB qA qna rfl rfl asize sep split na nb others alpha
  have first := overlap_trial G A B C a p aA sep ia iB ic split na high
  have flip : C=(B ∪ A)ᶜ := by rw [union_comm B A]; exact split
  have second := overlap_trial G B A C b q bB sep.symm iB ia ic flip nb high
  exact bad (overlap_average G A B C sep ic split six high t tc pure first second)

#print axioms six_common_sevens_cut

/-- At 87 edges and degree at most eight, a counterexample in H3 must have
two degree-seven vertices sharing at most five neighbors, all others of degree eight. -/
theorem cap_eight_five_common_at_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x ≤ 8)
    (types : 14 ≤ (univ.image (fun x => G.neighborFinset x)).card) :
    (∃ f : V → Bool, lossOn G univ f ≤ 34) ∨
      ∃ a b : V, a ≠ b ∧ G.degree a=7 ∧ G.degree b=7 ∧
        (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 5 ∧
        ∀ x, x ≠ a → x ≠ b → G.degree x=8 := by
  classical
  obtain cut | ⟨a,b,ab,da,db,ne,others⟩ := cap_eight_at_87 G sat.prop order mass cap types
  · exact Or.inl cut
  let C := G.neighborFinset a ∩ G.neighborFinset b
  have sa := (G.card_neighborFinset_eq_degree a).trans da
  have sb := (G.card_neighborFinset_eq_degree b).trans db
  have ca : C ⊆ G.neighborFinset a := inter_subset_left
  have cb : C ⊆ G.neighborFinset b := inter_subset_right
  have lim := card_le_card ca
  by_cases six : C.card=6
  · exact Or.inl (six_common_sevens_cut G sat order mass a b da db others six)
  have diff : C.card ≠ 7 := by
    intro seven
    exact ne ((eq_of_subset_of_card_le ca (by omega)).symm.trans (eq_of_subset_of_card_le cb (by omega)))
  exact Or.inr ⟨a,b,ab,da,db,show C.card≤5 by omega,others⟩

#print axioms cap_eight_five_common_at_87


private theorem independent_weight_87 (mass : G.edgeFinset.card=87)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (I : Finset V) (hi : Independent G I) :
    (∑ x∈I, G.degree x)≤69 := by
  classical
  have e := independent_identity G I hi
  have fail : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
  omega

/-- The total deficit outside a high neighborhood is determined by its
degree sum and the number of high vertices. -/
private theorem high_budget_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∀ a∈A, let S := G.neighborFinset a
           let w := ∑ x∈S, G.degree x
           w≤69 ∧ (∑ x∈Sᶜ, (8-G.degree x))+70=A.card+w := by
  classical
  intro A a ha S w
  let δ (x : V) := 8-G.degree x
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have ia := (obstruction_profile G ht order cap bad).1
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have sl (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun eq => ia a ha x ((da x).mpr eq) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have ds := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at ds
  have both := sum_add_sum_compl A δ
  rw [sum_eq_zero (fun x hx => show δ x=0 by simp [δ,(da x).mp hx]),zero_add] at both
  have split := sum_add_sum_compl S δ
  have budget := sum_congr (s₁:=S) rfl (fun x hx => Nat.sub_add_cancel (sl x hx))
  change (∑ x∈S, (δ x+G.degree x))=∑ _∈S, 8 at budget
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at budget
  change (∑ x∈S, δ x)+w=_ at budget
  change w≤69 ∧ (∑ x∈Sᶜ, δ x)+70=A.card+w
  exact ⟨independent_weight_87 G mass bad S (fun x hx y hy => neighbor_independent G ht a x y hx hy),by omega⟩


/-- With one or two degree-nine vertices, a failed cut would force exactly
two of them, with identical neighborhoods. Outside this common neighborhood
there would be six vertices seeing it five times, and five seeing it four
times. Every vertex outside other than the two roots would have degree eight. -/
private theorem few_high_rows_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    A.card≤2 → ∀ a∈A,
      let S := G.neighborFinset a
      let n (x : V) := (mask G S x).card
      let X := Sᶜ.filter (fun x => n x=5)
      let F := Sᶜ.filter (fun x => n x=4)
      (∑ x∈S, G.degree x)=68 ∧ A.card=2 ∧ (∀ z∈A, G.neighborFinset z=S) ∧ X.card=6 ∧ F.card=5 ∧
      (∀ x∈Sᶜ, x∈A ∨ x∈X ∨ x∈F) ∧ (∀ x∈Sᶜ, x∉A → G.degree x=8) := by
  classical
  intro A few a ha S n X F
  let C := A.filter fun x => G.neighborFinset x=S
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S, G.degree x
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have co : Sᶜ.card=13 := by rw [card_compl,order,nine]
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  obtain ⟨wu,bal⟩ := high_budget_87 G sat.prop order mass cap bad a ha
  change w≤69 at wu
  change (∑ x∈Sᶜ, δ x)+70=A.card+w at bal
  have lower (x) (ox : x∈Sᶜ) : 4≤n x := by
    have bound := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) ox
    have comp : 8≤G.degree x+δ x := by dsimp [δ]; omega
    have e := transfer G S {x} (disjoint_singleton_right.mpr (mem_compl.mp ox)) ind
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    have fail : 34<lossOn G univ (fun y => decide (y∈S∪{x})) := by by_contra! h; exact bad ⟨_,h⟩
    simp only [sum_singleton,mass] at e
    change _+2*(w+G.degree x)=2*87+4*n x at e; omega
  have adjBound {x y} (xy : G.Adj x y) : n x+n y≤9 := by
    have u := card_le_card (union_subset (inter_subset_right : mask G S x ⊆ S)
      (inter_subset_right : mask G S y ⊆ S))
    change (mask G S x ∪ mask G S y).card≤S.card at u
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at u
  have profile (x) (ox : x∈Sᶜ) (ne : G.neighborFinset x≠S) : n x=4 ∨ n x=5 := by
    have notSub : ¬G.neighborFinset x ⊆ S := fun sub => ne (equal_of_neighbor_subset G sat sub)
    obtain ⟨y,yx,ys⟩ := not_subset.mp notSub
    have lo := lower y (mem_compl.mpr ys)
    have hi := adjBound ((G.mem_neighborFinset _ _).mp yx)
    have := lower x ox; omega
  have inc := internal_sum G Sᶜ S
  have row (x) (hx : x∈S) : (mask G Sᶜ x).card=G.degree x := by
    have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy =>
      ind x hx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x∈Sᶜ, n x)=w at inc
  have tally (x) (ox : x∈Sᶜ) : n x=4+(if n x=5 then 1 else 0)+
      (if G.neighborFinset x=S then 5 else 0) := by
    by_cases same : G.neighborFinset x=S
    · have nx : n x=9 := by simp [n,mask,same,nine]
      simp [nx,same]
    · rcases profile x ox same with e|e <;> simp [e,same]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
    co,mul_zero,add_zero] at count
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x=S)=C := high_twins_eq G ia da ha
  rw [eqC] at count
  change w=13*4+X.card+C.card*5 at count
  have cx {x} (hx : x∈C) : G.neighborFinset x=S := (mem_filter.mp hx).2
  have dis : Disjoint C X := disjoint_left.mpr fun x hc hx => by
    have v : n x=9 := by simp [n,mask,cx hc,nine]
    have f : n x=5 := (mem_filter.mp hx).2
    omega
  have ix : Independent G (C∪X) := by
    intro x hx y hy xy
    rcases mem_union.mp hx with hc|hx <;> rcases mem_union.mp hy with hd|hy
    · exact ia x (mem_filter.mp hc).1 y (mem_filter.mp hd).1 xy
    · exact mem_compl.mp (mem_filter.mp hy).1 (cx hc ▸ (G.mem_neighborFinset _ _).mpr xy)
    · exact mem_compl.mp (mem_filter.mp hx).1 (cx hd ▸ (G.mem_neighborFinset _ _).mpr xy.symm)
    · have h := adjBound xy
      have fx : n x=5 := (mem_filter.mp hx).2
      have fy : n y=5 := (mem_filter.mp hy).2
      omega
  have cost := independent_weight_87 G mass bad _ ix
  rw [sum_union dis,sum_congr (s₁:=C) rfl (fun x hx => (da x).mp (mem_filter.mp hx).1),
    sum_const,Nat.nsmul_eq_mul] at cost
  have floor := sum_le_sum (s:=X) (fun (x : V) _ => show 8≤G.degree x+δ x by dsimp [δ]; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have sub := sum_le_sum_of_subset (f:=δ) (filter_subset (fun x => n x=5) Sᶜ)
  change (∑ x∈X, δ x)≤_ at sub
  have csub : C⊆A := filter_subset _ _
  have cc := card_le_card csub
  have nums : A.card=2 ∧ C.card=2 ∧ X.card=6 ∧ (∑ x∈Sᶜ, δ x)=0 := by omega
  have ce : C=A := eq_of_subset_of_card_le csub (by omega)
  have same (x) (hx : x∈A) : G.neighborFinset x=S := cx (ce ▸ hx)
  have parts (x) (hx : x∈Sᶜ) : x∈A ∨ x∈X ∨ x∈F := by
    by_cases tw : G.neighborFinset x=S
    · exact Or.inl ((da x).mpr ((G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card tw).trans nine)))
    · rcases profile x hx tw with h|h
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hx,h⟩))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
  have fc : F.card=5 := by
    have bound : ∀ x∈Sᶜ, (if G.neighborFinset x=S then 1 else 0)+
        (if n x=5 then 1 else 0)+(if n x=4 then 1 else 0)=(1:ℕ) := by
      intro x hx
      by_cases h : G.neighborFinset x=S
      · have e : n x=9 := by simp [n,mask,h,nine]
        simp [h,e]
      · rcases profile x hx h with e|e <;> simp [h,e]
    have t := sum_congr rfl bound
    simp only [sum_add_distrib,sum_boole,Nat.cast_id,eqC,sum_const,Nat.nsmul_eq_mul,co] at t
    change C.card+X.card+F.card=13 at t; omega
  refine ⟨show w=68 by omega,nums.1,same,nums.2.2.1,fc,parts,?_⟩
  intro x hx na
  have lo := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) hx
  have zero : δ x=0 := by omega
  have ne := mt (da x).mpr na
  have hi := cap x
  change 8-G.degree x=0 at zero; omega

/-- At 87 edges, one or two vertices of degree nine suffice for the
seventeen-deletion bound in a maximal triangle-free graph of degree at most
nine. There is no restriction on the number of neighborhood types. -/
theorem one_two_nines_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (pos : 0<(univ.filter (fun x => G.degree x=9)).card)
    (few : (univ.filter (fun x => G.degree x=9)).card≤2) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card from pos)
  let S := G.neighborFinset a
  let M := mask G S
  let X := Sᶜ.filter (fun x => (M x).card=5)
  let F := Sᶜ.filter (fun x => (M x).card=4)
  obtain ⟨weight,_,twins,six,five,parts,regular⟩ := few_high_rows_87 G sat order mass cap bad few a ha
  change X.card=6 at six; change F.card=5 at five
  change (∑ x∈S, G.degree x)=68 at weight
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
  have xf {x : V} (hx : x∈X) : (M x).card=5 := (mem_filter.mp hx).2
  have ff {x : V} (hx : x∈F) : (M x).card=4 := (mem_filter.mp hx).2
  have ms (x) : M x ⊆ S := inter_subset_right
  have dx {x : V} (hx : x∈X) : G.degree x=8 := by
    apply regular x (mem_filter.mp hx).1; intro high
    have same : G.neighborFinset x=S := twins x high
    have eq : (M x).card=9 := by simp [M,mask,same,nine]
    have five' := xf hx; omega
  have ix : Independent G X := by
    intro x hx y hy xy
    have u : M x ∪ M y ⊆ S := union_subset (ms x) (ms y)
    have h := card_le_card u
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S xy),xf hx,xf hy,nine] at h
    omega
  have ext (x) (hx : x∈X) : G.neighborFinset x \ S ⊆ F := by
    intro y hy
    have xy := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
    rcases parts y (mem_compl.mpr (mem_sdiff.mp hy).2) with ay|yy|fy
    · have v := (G.mem_neighborFinset _ _).mpr xy.symm
      have eq : G.neighborFinset y=S := twins y ay
      exact ((mem_compl.mp (mem_filter.mp hx).1) (eq ▸ v)).elim
    · exact (ix x hx y yy xy).elim
    · exact fy
  have three (x) (hx : x∈X) : (G.neighborFinset x \ S).card=3 := by
    have e := card_sdiff_add_card_inter (G.neighborFinset x) S
    change _+(M x).card=_ at e
    rw [G.card_neighborFinset_eq_degree,dx hx,xf hx] at e; omega
  have common (x y : V) (hx : x∈X) (hy : y∈X) : M x=M y := by
    let U := G.neighborFinset x \ S
    let W := G.neighborFinset y \ S
    have u : U ∪ W ⊆ F := union_subset (ext x hx) (ext y hy)
    have h := card_le_card u
    have e := card_union_add_card_inter U W
    have ux : U.card=3 := three x hx
    have wy : W.card=3 := three y hy
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<(U∩W).card by omega)
    have zf : z∈F := ext x hx (mem_inter.mp hz).1
    have zx : G.Adj x z := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp hz).1).1
    have zy : G.Adj y z := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp hz).2).1
    have comp (t) (ht : t∈X) (tz : G.Adj t z) : M t=S \ M z := by
      have incl : M t ⊆ S \ M z := fun v hv => mem_sdiff.mpr
        ⟨ms t hv,fun h => disjoint_left.mp (mask_disjoint G sat.prop S tz) hv h⟩
      apply eq_of_subset_of_card_le incl
      rw [card_sdiff_of_subset (ms z),nine,ff zf,xf ht]
    exact (comp x hx zx).trans (comp y hy zy).symm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  let D := M x
  let B := S \ D
  have bd : Disjoint X B := disjoint_left.mpr fun y xy by' =>
    mem_compl.mp (mem_filter.mp xy).1 (mem_sdiff.mp by').1
  have ind : Independent G (X∪B) := by
    have sep (p) (hp : p∈X) (q) (hq : q∈B) (edge : G.Adj p q) : False := by
      have mem : q∈M p := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,(mem_sdiff.mp hq).1⟩
      rw [common p x hp hx] at mem
      exact (mem_sdiff.mp hq).2 mem
    intro p hp q hq edge
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact ix p hp q hq edge
    · exact sep p hp q hq edge
    · exact sep q hq p hp edge.symm
    · exact neighbor_independent G sat.prop a p q (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 edge
  have split := sum_sdiff (ms x) (f:=fun z => G.degree z)
  change (∑ z∈B, G.degree z)+(∑ z∈D, G.degree z)=_ at split
  have sl (y) (hy : y∈D) : G.degree y≤8 := by
    have no : y∉A := fun hi => (obstruction_profile G sat.prop order cap bad).1 a ha y hi
      ((G.mem_neighborFinset _ _).mp (ms x hy))
    have ne : G.degree y≠9 := fun eq => no (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have hi := cap y; omega
  have ceil := sum_le_sum sl
  rw [sum_const,Nat.nsmul_eq_mul,show D.card=5 from xf hx] at ceil
  have cost := independent_identity G _ ind
  rw [sum_union bd,sum_congr (s₁:=X) rfl (fun y hy => dx hy),sum_const,Nat.nsmul_eq_mul,six,mass] at cost
  exact bad ⟨fun z => decide (z∈X∪B),by omega⟩

#print axioms one_two_nines_87

private theorem three_four_switch_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (few : (univ.filter (fun x => G.degree x=9)).card≤4)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let L := Sᶜ.filter fun x => n x=3
    (∀ x∈Sᶜ, 3≤n x) ∧ L.card≤2 ∧ (∀ x∈L, ∀ y∈L, x≠y → G.Adj x y) ∧
      (∀ x∈L, (∑ y∈Sᶜ, (8-G.degree y))+3≤(8-G.degree x)+(univ.filter (fun z => G.degree z=9)).card) ∧
      ∀ x∈Sᶜ, G.neighborFinset x≠S → 6≤n x →
        n x=6 ∧ G.degree x=7 ∧ ∃ y∈L, G.Adj x y := by
  classical
  intro S n L
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S, G.degree x
  let rem := ∑ x∈Sᶜ, δ x
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  obtain ⟨wu,bal⟩ := high_budget_87 G sat.prop order mass cap bad a (mem_filter.mpr ⟨mem_univ _,da⟩)
  change rem+70=(univ.filter (fun z => G.degree z=9)).card+w at bal
  have hi (x) (ox : x∈Sᶜ) : δ x≤rem := single_le_sum (fun _ _ => Nat.zero_le _) ox
  have sub (x y) (ox : x∈Sᶜ) (oy : y∈Sᶜ) (ne : x≠y) : δ x+δ y≤rem := by
    have p : ({x,y}:Finset V) ⊆ Sᶜ := insert_subset ox (singleton_subset_iff.mpr oy)
    have val := sum_le_sum_of_subset (f:=δ) p
    simpa [ne,rem] using val
  have gain (T : Finset V) (out : T ⊆ Sᶜ) (it : Independent G T) :
      w+(∑ x∈T, G.degree x)≤69+2*(∑ x∈T, n x) := by
    have e := transfer G S T (disjoint_left.mpr (fun x sx tx => mem_compl.mp (out tx) sx)) ind it
    have no : 34<lossOn G univ (fun x => decide (x∈S∪T)) := by by_contra! h; exact bad ⟨_,h⟩
    change _+2*(w+_)=2*G.edgeFinset.card+4*(∑ x∈T, n x) at e
    omega
  have one (x) (ox : x∈Sᶜ) : w+G.degree x≤69+2*n x := by
    have t := gain {x} (singleton_subset_iff.mpr ox)
      (fun y hy z hz => by simpa only [mem_singleton.mp hy,mem_singleton.mp hz] using G.loopless.irrefl x)
    simpa using t
  have comp (x) : 8≤G.degree x+δ x := by dsimp [δ]; omega
  have lower (x) (ox : x∈Sᶜ) : 3≤n x := by
    have := one x ox; have := hi x ox; have := comp x; omega
  have exhaust (x) (hx : x∈L) : rem+3≤δ x+(univ.filter (fun z => G.degree z=9)).card := by
    have ox := (mem_filter.mp hx).1
    have eq : n x=3 := (mem_filter.mp hx).2
    have := one x ox; have := hi x ox; have := comp x; omega
  have clique (x) (hx : x∈L) (y) (hy : y∈L) (ne : x≠y) : G.Adj x y := by
    by_contra no
    have ox := (mem_filter.mp hx).1; have oy := (mem_filter.mp hy).1
    have p : ({x,y}:Finset V) ⊆ Sᶜ := insert_subset ox (singleton_subset_iff.mpr oy)
    have it : Independent G {x,y} := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|h'
      · exact G.loopless.irrefl _
      · simpa only [mem_singleton.mp h'] using no
      · simp only [mem_singleton.mp h]; exact fun e => no e.symm
      · simp only [mem_singleton.mp h,mem_singleton.mp h']; exact G.loopless.irrefl _
    have t := gain _ p it
    have ex : n x=3 := (mem_filter.mp hx).2
    have ey : n y=3 := (mem_filter.mp hy).2
    simp [ne,ex,ey] at t
    have := sub x y ox oy ne; have := comp x; have := comp y; omega
  have atMost : L.card≤2 := by
    by_contra! h
    obtain ⟨U,ul,u3⟩ := exists_subset_card_eq (show 3≤L.card by omega)
    exact sat.prop U ⟨fun x hx y hy ne => clique x (ul hx) y (ul hy) ne,u3⟩
  refine ⟨lower,atMost,clique,exhaust,?_⟩
  intro x ox different big
  have ns : ¬G.neighborFinset x ⊆ S := fun inc => different (equal_of_neighbor_subset G sat inc)
  obtain ⟨y,ny,sy⟩ := not_subset.mp ns
  have bound (z) (adj : z∈G.neighborFinset x) : n x+n z≤9 := by
    have u : mask G S x ∪ mask G S z ⊆ S := union_subset inter_subset_right inter_subset_right
    have e := card_le_card u
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp adj)),nine] at e
  have small (z) (hz : z∈G.neighborFinset x \ S) : z∈L := by
    have out := mem_compl.mpr (mem_sdiff.mp hz).2
    have := lower z out; have := bound z (mem_sdiff.mp hz).1
    exact mem_filter.mpr ⟨out,by omega⟩
  have yl := small y (mem_sdiff.mpr ⟨ny,sy⟩)
  have ny3 : n y=3 := (mem_filter.mp yl).2
  have unique : (G.neighborFinset x \ S).card≤1 := card_le_one.mpr (by
    intro u hu v hv; by_contra neq
    exact neighbor_independent G sat.prop x u v (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
      (clique u (small u hu) v (small v hv) neq))
  have eq := card_sdiff_add_card_inter (G.neighborFinset x) S
  change _+n x=_ at eq
  rw [G.card_neighborFinset_eq_degree] at eq
  have present : (G.neighborFinset x \ S).Nonempty := ⟨y,mem_sdiff.mpr ⟨ny,sy⟩⟩
  have := card_pos.mpr present
  have := bound y ny
  exact ⟨by omega,by omega,y,yl,(G.mem_neighborFinset _ _).mp ny⟩

/-- Around any of exactly three degree-nine vertices, all non-twins outside
its neighborhood see three, four or five of its neighbors. At most two see
three, and they must be adjacent. Each such vertex accounts for the entire
degree deficit outside the neighborhood. -/
theorem three_nines_root_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let L := Sᶜ.filter fun x => n x=3
    (∀ x∈Sᶜ, G.neighborFinset x≠S → 3≤n x ∧ n x≤5) ∧
      L.card≤2 ∧ (∀ x∈L, ∀ y∈L, x≠y → G.Adj x y) ∧
      ∀ x∈L, (∑ y∈Sᶜ, (8-G.degree y))=8-G.degree x := by
  classical
  intro S n L
  obtain ⟨lower,sz,clique,spent,six⟩ := three_four_switch_87 G sat order mass cap (by omega) bad a da
  have sub (x) (ox : x∈Sᶜ) : 8-G.degree x≤∑ z∈Sᶜ, (8-G.degree z) :=
    single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) ox
  have allDef (y) (hy : y∈L) : (∑ z∈Sᶜ, (8-G.degree z))=8-G.degree y := by
    have e := spent y hy
    change (∑ z∈Sᶜ, (8-G.degree z))+3≤(8-G.degree y)+_ at e
    rw [three] at e; have := sub y (mem_filter.mp hy).1; omega
  refine ⟨?_,sz,clique,allDef⟩
  intro x ox different
  refine ⟨lower x ox,?_⟩
  by_contra! big
  obtain ⟨_,dx,y,hy,xy⟩ := six x ox different big
  have inc : ({x,y}:Finset V)⊆Sᶜ := insert_subset ox (singleton_subset_iff.mpr (mem_filter.mp hy).1)
  have e := sum_le_sum_of_subset (f:=fun z => 8-G.degree z) inc
  rw [sum_insert (show x∉({y}:Finset V) by simpa using xy.ne),sum_singleton,dx,allDef y hy] at e
  omega

#print axioms three_nines_root_87

/-- If there are exactly three high vertices, all three have the same
nine neighbors. Among the other ten vertices, the number seeing five of
these neighbors equals the number seeing three plus the outside deficit. -/
theorem three_nines_twins_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∀ a∈A, let S := G.neighborFinset a
           let n (x : V) := (G.neighborFinset x ∩ S).card
           let deficit := ∑ x∈Sᶜ, (8-G.degree x)
           (∀ b∈A, G.neighborFinset b=S) ∧ deficit≤2 ∧
             (Sᶜ.filter (fun x => n x=5)).card=(Sᶜ.filter (fun x => n x=3)).card+deficit := by
  classical
  intro A
  let C (a : V) := A.filter fun x => G.neighborFinset x=G.neighborFinset a
  have ia : Independent G A := (obstruction_profile G sat.prop order cap bad).1
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have profile (a) (ha : a∈A) :
      let S := G.neighborFinset a
      let n (x : V) := (mask G S x).card
      let X := Sᶜ.filter fun x => n x=5
      let L := Sᶜ.filter fun x => n x=3
      let rem := ∑ x∈Sᶜ, (8-G.degree x)
      2≤(C a).card ∧ rem≤2 ∧ 15+rem+L.card=X.card+5*(C a).card := by
    intro S n X L rem
    let w := ∑ x∈S, G.degree x
    have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
    have co : Sᶜ.card=13 := by rw [card_compl,order,nine]
    obtain ⟨wu,bal⟩ := high_budget_87 G sat.prop order mass cap bad a ha
    rw [three] at bal
    change rem+70=3+w at bal; change w≤69 at wu
    have range := (three_nines_root_87 G sat order mass cap three bad a ((da a).mp ha)).1
    have inc := internal_sum G Sᶜ S
    have row (x) (hx : x∈S) : (mask G Sᶜ x).card=G.degree x := by
      have ns : G.neighborFinset x ⊆ Sᶜ := fun y hy => mem_compl.mpr fun sy =>
        neighbor_independent G sat.prop a x y hx sy ((G.mem_neighborFinset _ _).mp hy)
      simp [mask,inter_eq_left.mpr ns]
    rw [sum_congr rfl row] at inc
    change (∑ x∈Sᶜ, n x)=w at inc
    have eqC : Sᶜ.filter (fun x => G.neighborFinset x=S)=C a := high_twins_eq G ia da ha
    have tally (x) (hx : x∈Sᶜ) : n x+(if n x=3 then 1 else 0)=
        4+(if n x=5 then 1 else 0)+(if G.neighborFinset x=S then 5 else 0) := by
      by_cases eq : G.neighborFinset x=S
      · have e : n x=9 := by simp [n,mask,eq,nine]
        simp [eq,e]
      · have ⟨lo,hi⟩ := range x hx eq
        change 3≤n x at lo; change n x≤5 at hi
        rcases (show n x=3 ∨ n x=4 ∨ n x=5 by omega) with e|e|e <;> simp [e,eq]
    have h := sum_congr rfl tally
    simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,
      co,mul_zero,add_zero,eqC] at h
    change w+L.card=13*4+X.card+(C a).card*5 at h
    have independent : Independent G X := by
      intro x hx y hy xy
      have u : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
      have e := card_le_card u
      rw [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at e
      change n x+n y≤9 at e
      have px : n x=5 := (mem_filter.mp hx).2
      have py : n y=5 := (mem_filter.mp hy).2
      omega
    have cost := independent_weight_87 G mass bad X independent
    have floor := sum_le_sum (s:=X) (fun (x : V) _ => show 8≤G.degree x+(8-G.degree x) by omega)
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
    have sub := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (filter_subset (fun x => n x=5) Sᶜ)
    change (∑ x∈X, (8-G.degree x))≤rem at sub
    omega
  intro a ha S n rem
  have same (b) (hb : b∈A) : G.neighborFinset b=S := by
    by_contra no
    have dis : Disjoint (C a) (C b) := disjoint_left.mpr fun x hx hy =>
      no ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    have sub := card_le_card (show C a ∪ C b ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at sub
    have ca := (profile a ha).1; have cb := (profile b hb).1
    change A.card=3 at three; omega
  have full : C a=A := filter_true_of_mem same
  obtain ⟨_,budget,count⟩ := profile a ha
  rw [full,show A.card=3 from three] at count
  change 15+rem+(Sᶜ.filter (fun x => n x=3)).card=(Sᶜ.filter (fun x => n x=5)).card+5*3 at count
  exact ⟨same,budget,by omega⟩

#print axioms three_nines_twins_87


omit [Fintype V] in
private theorem loss_on_union (T S : Finset V) (dis : Disjoint T S) (c : V → Bool) :
    lossOn G (T∪S) c=lossOn G T c+lossOn G S c+2*(∑ x∈S, ∑ y∈T, mono G c x y) := by
  classical
  have rev : (∑ x∈T, ∑ y∈S, mono G c x y)=∑ y∈S, ∑ x∈T, mono G c y x :=
    sum_comm.trans (sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      simp only [mono,G.adj_comm x y,eq_comm (a:=c x) (b:=c y)])
  simp only [lossOn,sum_union dis,sum_add_distrib,rev]
  omega

/-- Color an independent set S against a prescribed split P,Q. Each row
costs its smaller number of attachments. Only edges internal to Q need
be charged when P is independent. -/
private theorem split_row_coloring (P Q S : Finset V) (pq : Disjoint P Q)
    (sep : Disjoint (P∪Q) S) (ip : Independent G P) (isS : Independent G S) :
    ∃ c : V → Bool, lossOn G ((P∪Q)∪S) c =
      (∑ x∈Q, (mask G Q x).card)+2*(∑ x∈S, min (mask G P x).card (mask G Q x).card) := by
  classical
  let c (x : V) := if x∈S then decide ((mask G P x).card≤(mask G Q x).card) else decide (x∈P)
  have cp (x) (hx : x∈P) : c x=true := by simp [c,hx,disjoint_left.mp sep (mem_union_left _ hx)]
  have cq (x) (hx : x∈Q) : c x=false := by
    simp [c,disjoint_left.mp sep (mem_union_right _ hx),disjoint_right.mp pq hx]
  have zero (T : Finset V) (it : Independent G T) : lossOn G T c=0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [mono,it x hx y hy]
  have row (U : Finset V) (x : V) : (∑ y∈U, arc G x y)=(mask G U x).card := by
    rw [show mask G U x=U.filter (G.Adj x) by ext; simp [mask,and_comm]]
    simp [arc]
  have allQ : lossOn G Q c=∑ x∈Q, (mask G Q x).card := by
    apply sum_congr rfl; intro x hx; rw [← row]
    exact sum_congr rfl fun y hy => by simp [mono,arc,cq x hx,cq y hy]
  have diff (x) (hx : x∈Q) : (∑ y∈P, mono G c x y)=0 :=
    sum_eq_zero fun y hy => by simp [mono,cq x hx,cp y hy]
  have mix (x) (hx : x∈S) : (∑ y∈P∪Q, mono G c x y)=min (mask G P x).card (mask G Q x).card := by
    rw [sum_union pq]
    by_cases le : (mask G P x).card≤(mask G Q x).card
    · have cx : c x=true := by simp [c,hx,le]
      rw [min_eq_left le,← row P x,sum_eq_zero (s:=Q) (fun y hy => by simp [mono,cx,cq y hy]),add_zero]
      exact sum_congr rfl fun y hy => by simp [mono,arc,cx,cp y hy]
    · have cx : c x=false := by simp [c,hx,le]
      rw [min_eq_right (by omega),← row Q x,sum_eq_zero (s:=P) (fun y hy => by simp [mono,cx,cp y hy]),zero_add]
      exact sum_congr rfl fun y hy => by simp [mono,arc,cx,cq y hy]
  refine ⟨c,?_⟩
  rw [loss_on_union G _ _ sep,loss_on_union G _ _ pq,zero P ip,zero S isS,allQ,
    sum_eq_zero diff,sum_congr rfl mix]
  omega

/-- A ten-vertex four-regular residual with forty attachments from an
independent nine-set leaves at most one monochromatic edge before the
three high vertices are restored. -/
private theorem regular_ten_rows (ht : G.CliqueFree 3) (T S : Finset V)
    (sep : Disjoint T S) (ten : T.card=10) (nine : S.card=9) (ind : Independent G S)
    (reg : ∀ x∈T, (mask G T x).card=4) (size : ∀ s∈S, (mask G T s).card≤5)
    (total : (∑ s∈S, (mask G T s).card)=40) :
    ∃ c : V → Bool, lossOn G (T∪S) c≤2 := by
  classical
  have full : ∃ s∈S, (mask G T s).card=5 := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun x hx => show (mask G T x).card≤4 by have := size x hx; have := no x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,nine,total] at h; omega
  obtain ⟨s,hs,ps⟩ := full
  let P := mask G T s
  let Q := T \ P
  have pt : P⊆T := inter_subset_right
  have qt : Q⊆T := sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hx hq => (mem_sdiff.mp hq).2 hx
  have cov : P∪Q=T := union_sdiff_of_subset pt
  change P.card=5 at ps
  have qs : Q.card=5 := by dsimp only [Q]; rw [card_sdiff_of_subset pt,ten,ps]
  have ip : Independent G P := fun x hx y hy =>
    neighbor_independent G ht s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have crossP (p) (hp : p∈P) : (mask G Q p).card=4 := by
    have z : mask G P p=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ip p hp y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have e := mask_add G p P Q pq
    rw [cov,reg p (pt hp),z,card_empty,zero_add] at e; exact e.symm
  have capQ (q) (hq : q∈Q) : (mask G P q).card≤4 :=
    (card_le_card (show mask G P q ⊆ mask G T q from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,pt (mem_inter.mp h).2⟩)).trans_eq (reg q (qt hq))
  have sumQ : (∑ q∈Q, (mask G P q).card)=20 := by
    rw [internal_sum G Q P,sum_congr rfl crossP,sum_const,Nat.nsmul_eq_mul,ps]
  have crossQ (q) (hq : q∈Q) : (mask G P q).card=4 := by
    by_contra ne
    have e := sum_lt_sum capQ ⟨q,hq,lt_of_le_of_ne (capQ q hq) ne⟩
    rw [sumQ,sum_const,Nat.nsmul_eq_mul,qs] at e; omega
  have zeroQ (q) (hq : q∈Q) : (mask G Q q).card=0 := by
    have e := mask_add G q P Q pq
    rw [cov,reg q (qt hq),crossQ q hq] at e; omega
  have mixed_bound (x) (hx : x∈S) : 3*min (mask G P x).card (mask G Q x).card+(mask G T x).card≤5 := by
    have sum := mask_add G x P Q pq
    rw [cov] at sum
    by_cases lp : (mask G P x).Nonempty
    · by_cases lq : (mask G Q x).Nonempty
      · obtain ⟨p,hp⟩ := lp; obtain ⟨q,hq⟩ := lq
        have bound (K : Finset V) (v : V) (hv : G.Adj x v) : (mask G K x).card+(mask G K v).card≤K.card := by
          have u : mask G K x ∪ mask G K v ⊆ K := union_subset inter_subset_right inter_subset_right
          have e := card_le_card u
          rwa [card_union_of_disjoint (mask_disjoint G ht K hv)] at e
        have l := bound P q ((G.mem_neighborFinset _ _).mp (mem_inter.mp hq).1)
        have r := bound Q p ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1)
        rw [crossQ q (mem_inter.mp hq).2,ps] at l
        rw [crossP p (mem_inter.mp hp).2,qs] at r; omega
      · rw [not_nonempty_iff_eq_empty.mp lq]; simp [size x hx]
    · rw [not_nonempty_iff_eq_empty.mp lp]; simp [size x hx]
  have budget := sum_le_sum mixed_bound
  simp only [sum_add_distrib,← mul_sum,total,sum_const,Nat.nsmul_eq_mul,nine] at budget
  obtain ⟨c,e⟩ := split_row_coloring G P Q S pq (cov ▸ sep) ip ind
  rw [cov,sum_eq_zero zeroQ,zero_add] at e
  exact ⟨c,by omega⟩


private theorem three_twin_parts (ht : G.CliqueFree 3) (order : Fintype.card V=22) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let T := Sᶜ \ A
    (∀ b∈A, G.neighborFinset b=S) → A⊆Sᶜ ∧ T.card=10 ∧
      (∀ x∈T, (mask G T x).card+(mask G S x).card=G.degree x) ∧
      (∀ s∈S, (mask G T s).card+3=G.degree s) ∧ (∀ s∈S, (mask G T s).card≤5) := by
  classical
  intro A S T twins
  have ac : A⊆Sᶜ := fun b hb => mem_compl.mpr fun bs =>
    G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp ((twins b hb).symm ▸ bs))
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ten : T.card=10 := by
    dsimp only [T]; rw [card_sdiff_of_subset ac,card_compl,order,nine,show A.card=3 from three]
  have sep : Disjoint T S := disjoint_left.mpr fun _ hx => mem_compl.mp (mem_sdiff.mp hx).1
  have row (s) (hs : s∈S) : (mask G T s).card+3=G.degree s := by
    have cover : mask G T s ∪ A=G.neighborFinset s := by
      ext y
      constructor
      · intro hy
        rcases mem_union.mp hy with h|h
        · exact (mem_inter.mp h).1
        · apply (G.mem_neighborFinset _ _).mpr
          exact ((G.mem_neighborFinset _ _).mp (show s∈G.neighborFinset y by rwa [twins y h])).symm
      · intro hy
        by_cases h : y∈A
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨mem_compl.mpr fun ys =>
            neighbor_independent G ht a s y hs ys ((G.mem_neighborFinset _ _).mp hy),h⟩⟩)
    have di : Disjoint (mask G T s) A :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2
    have e := congrArg card cover
    rwa [card_union_of_disjoint di,show A.card=3 from three,G.card_neighborFinset_eq_degree] at e
  refine ⟨ac,ten,?_,row,?_⟩
  · intro x hx
    have sub : G.neighborFinset x ⊆ T∪S := by
      intro y hy
      by_cases ys : y∈S
      · exact mem_union_right _ ys
      · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_compl.mpr ys,fun ya => ?_⟩)
        have yx := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm
        rw [twins y ya] at yx
        exact mem_compl.mp (mem_sdiff.mp hx).1 yx
    rw [← mask_add G x T S sep]
    exact (congrArg card (inter_eq_left.mpr sub)).trans (G.card_neighborFinset_eq_degree x)
  · intro s hs
    have e := row s hs
    have ne : G.degree s≠9 := fun ds => mem_compl.mp (ac (mem_filter.mpr ⟨mem_univ _,ds⟩)) hs
    have := cap s; omega

private theorem restore_three_high (S : Finset V) (c : V → Bool)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) :
    let A := univ.filter fun x => G.degree x=9
    let T := Sᶜ \ A
    A⊆Sᶜ → ∃ f : V → Bool, lossOn G univ f≤lossOn G (T∪S) c+24 := by
  classical
  intro A T ac
  have clear : Disjoint (T∪S) A := disjoint_left.mpr fun _ h ha =>
    (mem_union.mp h).elim (fun ht => (mem_sdiff.mp ht).2 ha) (mem_compl.mp (ac ha))
  have cover : (T∪S)∪A=univ := by ext x; simp only [T,mem_union,mem_sdiff,mem_compl,mem_univ,iff_true]; tauto
  obtain ⟨f,hf⟩ := extend_cut G (T∪S) A c clear
  have cost (x) (hx : x∈A) : 2*(G.degree x/2)=8 := by rw [(mem_filter.mp hx).2]
  rw [cover,sum_congr rfl cost,sum_const,Nat.nsmul_eq_mul,show A.card=3 from three] at hf
  exact ⟨f,hf⟩

/-- Three degree-nine twins share S. If each of the ten remaining vertices
has degree eight and exactly four neighbors in S, thirteen edge deletions
suffice to make the graph bipartite. The bound counts both orientations. -/
theorem regular_three_twin_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ x, G.degree x≤9) (three : (univ.filter (fun x => G.degree x=9)).card=3)
    (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let T := Sᶜ \ A
    (∀ b∈A, G.neighborFinset b=S) →
    (∀ x∈T, G.degree x=8 ∧ (G.neighborFinset x ∩ S).card=4) →
    ∃ c : V → Bool, lossOn G univ c≤26 := by
  classical
  intro A S T twins regular
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  obtain ⟨ac,ten,parts,_,size⟩ := three_twin_parts G ht order cap three a da twins
  have sep : Disjoint T S := disjoint_left.mpr fun _ hx => mem_compl.mp (mem_sdiff.mp hx).1
  have inda : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have reg (x) (hx : x∈T) : (mask G T x).card=4 := by
    have e := parts x hx
    change (mask G T x).card+(G.neighborFinset x ∩ S).card=G.degree x at e
    rw [(regular x hx).1,(regular x hx).2] at e; omega
  have total : (∑ s∈S, (mask G T s).card)=40 := by
    rw [internal_sum G S T,sum_congr rfl (fun x hx => show (mask G S x).card=4 from (regular x hx).2),sum_const,Nat.nsmul_eq_mul,ten]
  obtain ⟨c,hc⟩ := regular_ten_rows G ht T S sep ten nine inda reg size total
  obtain ⟨f,hf⟩ := restore_three_high G S c three ac
  change lossOn G univ f≤lossOn G (T∪S) c+24 at hf
  exact ⟨f,by omega⟩

/-- In the 87-edge three-high-vertex case, zero outside deficit and
no vertex with exactly three neighbors of the high root suffice to
meet the required cut bound. -/
theorem three_nines_zero_profile_87 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    (∑ x∈Sᶜ, (8-G.degree x))=0 →
    (Sᶜ.filter (fun x => (G.neighborFinset x ∩ S).card=3)).card=0 →
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  intro S deficit noThree
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let n (x : V) := (G.neighborFinset x ∩ S).card
  obtain ⟨twins,_,count⟩ := three_nines_twins_87 G sat order mass cap three bad a (mem_filter.mpr ⟨mem_univ _,da⟩)
  change (Sᶜ.filter (fun x => n x=5)).card=(Sᶜ.filter (fun x => n x=3)).card+_ at count
  change (Sᶜ.filter (fun x => n x=3)).card=0 at noThree
  rw [deficit,noThree] at count
  have range := (three_nines_root_87 G sat order mass cap three bad a da).1
  have regular (x) (hx : x∈Sᶜ \ A) : G.degree x=8 ∧ n x=4 := by
    obtain ⟨out,other⟩ := mem_sdiff.mp hx
    have ne : G.degree x≠9 := fun dx => other (mem_filter.mpr ⟨mem_univ _,dx⟩)
    have low : 8-G.degree x≤∑ y∈Sᶜ, (8-G.degree y) := single_le_sum (f:=fun y => 8-G.degree y) (fun _ _ => Nat.zero_le _) out
    rw [deficit] at low
    have noTwin : G.neighborFinset x≠S := fun e => ne ((G.card_neighborFinset_eq_degree x).symm.trans
      ((congrArg Finset.card e).trans ((G.card_neighborFinset_eq_degree a).trans da)))
    have bounds : 3≤n x ∧ n x≤5 := range x out noTwin
    have n3 : n x≠3 := fun h => by
      have pos := card_pos.mpr (show (Sᶜ.filter (fun y => n y=3)).Nonempty from ⟨x,mem_filter.mpr ⟨out,h⟩⟩)
      omega
    have n5 : n x≠5 := fun h => by
      have pos := card_pos.mpr (show (Sᶜ.filter (fun y => n y=5)).Nonempty from ⟨x,mem_filter.mpr ⟨out,h⟩⟩)
      omega
    have := cap x; omega
  obtain ⟨c,hc⟩ := regular_three_twin_cut G sat.prop order cap three a da twins regular
  exact bad ⟨c,by omega⟩

#print axioms regular_three_twin_cut
#print axioms three_nines_zero_profile_87

/-- In a triangle-free graph with an induced bipartition of size five on
each side, a row meeting both sides has at most three entries if all
internal degrees are at least three and at most three vertices have
internal degree three. A two-by-two empty rectangle would require four. -/
private theorem mixed_five_row (ht : G.CliqueFree 3) (P Q X : Finset V)
    (pq : Disjoint P Q) (ps : P.card=5) (qs : Q.card=5) (xs : X.card≤3)
    (ip : Independent G P) (iq : Independent G Q)
    (deg : ∀ z∈P∪Q, 3≤(mask G (P∪Q) z).card)
    (low : ∀ z∈P∪Q, (mask G (P∪Q) z).card≤3 → z∈X)
    (x : V) (hitP : (mask G P x).Nonempty) (hitQ : (mask G Q x).Nonempty) :
    (mask G (P∪Q) x).card≤3 := by
  classical
  have side (B C : Finset V) (bc : B∪C=P∪Q) (dj : Disjoint B C)
      (ind : Independent G B) (sz : C.card=5) (z) (hz : z∈mask G B x) :
      (mask G C x).card+(mask G (P∪Q) z).card≤5 := by
    have zb := (mem_inter.mp hz).2
    have zero : mask G B z=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ind z zb y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have inc : mask G C x∪mask G C z ⊆ C := union_subset inter_subset_right inter_subset_right
    have e := card_le_card inc
    rw [card_union_of_disjoint (mask_disjoint G ht C ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)),sz] at e
    rwa [← bc,mask_add G z B C dj,zero,card_empty,zero_add]
  have ep := side P Q rfl pq ip qs
  have eq := side Q P (union_comm _ _) pq.symm iq ps
  obtain ⟨p,hp⟩ := hitP
  obtain ⟨q,hq⟩ := hitQ
  have pd := deg p (mem_union_left _ (mem_inter.mp hp).2)
  have qd := deg q (mem_union_right _ (mem_inter.mp hq).2)
  have lp := eq q hq
  have lq := ep p hp
  rw [mask_add G x P Q pq]
  by_contra! big
  have sub : mask G P x ∪ mask G Q x ⊆ X := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · apply low z (mem_union_left _ (mem_inter.mp h).2)
      have := ep z h; omega
    · apply low z (mem_union_right _ (mem_inter.mp h).2)
      have := eq z h; omega
  have e := card_le_card sub
  rw [card_union_of_disjoint (pq.mono (show mask G P x⊆P from inter_subset_right)
    (show mask G Q x⊆Q from inter_subset_right))] at e
  omega

/-- For an 87-edge graph with three vertices of degree nine, if two
ordinary vertices each see exactly three neighbors of a high root,
the required cut exists. Maximality forces three mixed rows, which
would bound the forty incidences between the nine-set and the ten-set
by thirty-nine. -/
theorem three_nines_pair_low_87 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    2≤(Sᶜ.filter (fun x => (G.neighborFinset x ∩ S).card=3)).card →
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  intro S two
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let T := Sᶜ \ A
  let n (x : V) := (mask G S x).card
  let L := Sᶜ.filter fun x => n x=3
  let X := Sᶜ.filter fun x => n x=5
  let d := ∑ x∈Sᶜ, (8-G.degree x)
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  obtain ⟨twins,_,five⟩ := three_nines_twins_87 G sat order mass cap three bad a ha
  obtain ⟨range,atMost,clique,all⟩ := three_nines_root_87 G sat order mass cap three bad a da
  change L.card≤2 at atMost
  change 2≤L.card at two
  obtain ⟨u,ul,v,vl,ne⟩ := one_lt_card.mp (show 1<L.card by omega)
  have uv := clique u ul v vl ne
  have duo : ({u,v}:Finset V)⊆Sᶜ :=
    insert_subset (mem_filter.mp ul).1 (singleton_subset_iff.mpr (mem_filter.mp vl).1)
  have pair := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) duo
  have ru : d=8-G.degree u := all u ul
  have rv : d=8-G.degree v := all v vl
  have pairBound : (8-G.degree u)+(8-G.degree v)≤d := by simpa [ne,d] using pair
  have dz : d=0 := by omega
  change X.card=L.card+d at five
  have xs : X.card≤3 := by omega
  obtain ⟨ac,ten,parts,rows,size⟩ := three_twin_parts G sat.prop order cap three a da twins
  change T.card=10 at ten
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  change ∀ b∈A, G.neighborFinset b=S at twins
  have high (z) (hz : z∈A) : n z=9 := by simp [n,mask,twins z hz,nine]
  have ordinary (z) (hz : z∈L) : z∈T := mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun h => by
    have h₃ : n z=3 := (mem_filter.mp hz).2
    have := high z h; omega⟩
  have degreeT (z) (hz : z∈T) : (mask G T z).card+n z=8 := by
    have point := single_le_sum (f:=fun w => 8-G.degree w) (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hz).1
    change 8-G.degree z≤d at point
    have low : G.degree z≠9 := fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap z
    exact (parts z hz).trans (by omega)
  have upper (z) (hz : z∈T) : n z≤5 := by
    apply (range z (mem_sdiff.mp hz).1 ?_).2
    intro e
    have eq : G.degree z=9 := (G.card_neighborFinset_eq_degree z).symm.trans ((congrArg card e).trans nine)
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
  let P := mask G T u
  let Q := mask G T v
  have sz (z) (hz : z∈L) : (mask G T z).card=5 := by
    have e := degreeT z (ordinary z hz)
    have h : n z=3 := (mem_filter.mp hz).2
    omega
  have ps : P.card=5 := sz u ul
  have qs : Q.card=5 := sz v vl
  have pq : Disjoint P Q := mask_disjoint G sat.prop T uv
  have cov : P∪Q=T := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    (by rw [card_union_of_disjoint pq,ps,qs,ten])
  have ind (z) : Independent G (mask G T z) := fun x hx y hy =>
    neighbor_independent G sat.prop z x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have minDeg (z) (hz : z∈P∪Q) : 3≤(mask G (P∪Q) z).card := by
    rw [cov] at hz ⊢; have := degreeT z hz; have := upper z hz; omega
  have lowDeg (z) (hz : z∈P∪Q) (lo : (mask G (P∪Q) z).card≤3) : z∈X := by
    rw [cov] at hz lo
    have := degreeT z hz; have := upper z hz
    exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1,by omega⟩
  have hit (s) (hs : s∈S) (z) (hz : z∈L) (miss : s∉mask G S z) :
      (mask G (mask G T z) s).Nonempty := by
    have nz : z≠s := fun eq => mem_compl.mp (mem_filter.mp hz).1 (eq ▸ hs)
    have no : ¬G.Adj z s := fun e => miss (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hs⟩)
    obtain ⟨B,iz,is',cz,cs⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat nz no
    have one : B.card=1 := by have c := cz.2; rw [card_insert_of_notMem iz] at c; omega
    obtain ⟨y,rfl⟩ := card_eq_one.mp one
    have zy : G.Adj z y := cz.1 (by simp) (by simp) (by simpa using iz)
    have sy : G.Adj s y := cs.1 (by simp) (by simp) (by simpa using is')
    have yt : y∈T := mem_sdiff.mpr ⟨mem_compl.mpr (fun ys => neighbor_independent G sat.prop a s y hs ys sy),
      fun ya => by
        have h := (G.mem_neighborFinset _ _).mpr zy.symm
        rw [twins y ya] at h
        exact mem_compl.mp (mem_filter.mp hz).1 h⟩
    exact ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sy,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zy,yt⟩⟩⟩
  let R := mask G S u ∪ mask G S v
  have rs : R⊆S := union_subset inter_subset_right inter_subset_right
  have six : R.card=6 := by
    rw [show R=mask G S u ∪ mask G S v from rfl,card_union_of_disjoint (mask_disjoint G sat.prop S uv)]
    change n u+n v=6
    rw [show n u=3 from (mem_filter.mp ul).2,show n v=3 from (mem_filter.mp vl).2]
  have rowBound (s) (hs : s∈S) : (mask G T s).card≤3+(if s∈R then 2 else 0) := by
    by_cases h : s∈R
    · have e : (mask G T s).card≤5 := size s hs
      simp only [if_pos h]; omega
    · rw [if_neg h,add_zero,← cov]
      exact mixed_five_row G sat.prop P Q X pq ps qs xs (ind u) (ind v) minDeg lowDeg s
        (hit s hs u ul fun hu => h (mem_union_left _ hu)) (hit s hs v vl fun hv => h (mem_union_right _ hv))
  have counts := sum_le_sum rowBound
  have inside : S.filter (fun x => x∈R)=R := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨rs h,h⟩⟩
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_ite,inside,mul_zero,add_zero,nine,six] at counts
  have inc : (∑ s∈S, ((mask G T s).card+3))=∑ s∈S, G.degree s := sum_congr rfl rows
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at inc
  have budget := (high_budget_87 G sat.prop order mass cap bad a ha).2
  change d+70=A.card+∑ s∈S, G.degree s at budget
  rw [dz,show A.card=3 from three] at budget
  omega

#print axioms three_nines_pair_low_87

private theorem five_split_cut (ht : G.CliqueFree 3) (P Q S X : Finset V) (pq : Disjoint P Q)
    (sep : Disjoint (P∪Q) S) (ps : P.card=5) (qs : Q.card=5) (nine : S.card=9) (xs : X.card≤3)
    (ip : Independent G P) (iq : Independent G Q) (isS : Independent G S)
    (deg : ∀ z∈P∪Q, 3≤(mask G (P∪Q) z).card)
    (low : ∀ z∈P∪Q, (mask G (P∪Q) z).card≤3 → z∈X)
    (size : ∀ s∈S, (mask G (P∪Q) s).card≤5) (total : 40≤∑ s∈S, (mask G (P∪Q) s).card) :
    ∃ c : V → Bool, lossOn G ((P∪Q)∪S) c≤4 := by
  classical
  have budget (s) (hs : s∈S) :
      2*min (mask G P s).card (mask G Q s).card+(mask G (P∪Q) s).card≤5 := by
    by_cases hp : (mask G P s).Nonempty
    · by_cases hq : (mask G Q s).Nonempty
      · have smallRow := mixed_five_row G ht P Q X pq ps qs xs ip iq deg low s hp hq
        have split := mask_add G s P Q pq
        omega
      · rw [not_nonempty_iff_eq_empty.mp hq]; simp [size s hs]
    · rw [not_nonempty_iff_eq_empty.mp hp]; simp [size s hs]
  have sum := sum_le_sum budget
  simp only [sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul,nine] at sum
  have zero (q) (hq : q∈Q) : (mask G Q q).card=0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy => iq q hq y (mem_inter.mp hy).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  obtain ⟨c,e⟩ := split_row_coloring G P Q S pq sep ip isS
  rw [sum_eq_zero zero,zero_add] at e
  exact ⟨c,by omega⟩

/-- One internal degree five, and at most one unit of degree shortfall
and excess relative to four, force a five-by-five bipartite split.
At most two of the forty attachment edges are then lost. -/
private theorem almost_regular_ten_cut (ht : G.CliqueFree 3) (T S L X : Finset V)
    (sep : Disjoint T S) (ten : T.card=10) (nine : S.card=9) (isS : Independent G S)
    (oneL : L.card≤1) (oneX : X.card≤1)
    (lower : ∀ z∈T, 4≤(mask G T z).card+(if z∈X then 1 else 0))
    (upper : ∀ z∈T, (mask G T z).card≤4+(if z∈L then 1 else 0))
    (u : V) (five : (mask G T u).card=5)
    (size : ∀ s∈S, (mask G T s).card≤5) (total : (∑ s∈S, (mask G T s).card)=40) :
    ∃ c : V → Bool, lossOn G (T∪S) c≤4 := by
  classical
  let P := mask G T u
  let Q := T \ P
  have pt : P⊆T := inter_subset_right
  have qt : Q⊆T := sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp
  have cov : P∪Q=T := union_sdiff_of_subset pt
  have ps : P.card=5 := five
  have qs : Q.card=5 := by dsimp only [Q]; rw [card_sdiff_of_subset pt,ten,ps]
  have ip : Independent G P := fun x hx y hy =>
    neighbor_independent G ht u x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have cross (p) (hp : p∈P) : (mask G Q p).card=(mask G T p).card := by
    have h : mask G P p=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ip p hp y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    rw [← cov,mask_add G p P Q pq,h,card_empty,zero_add]
  have small (K B : Finset V) : (K.filter (fun x => x∈B)).card≤B.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have fromP : 19≤∑ q∈Q, (mask G P q).card := by
    rw [internal_sum G Q P,sum_congr rfl cross]
    have h := sum_le_sum (s:=P) (fun p hp => lower p (pt hp))
    simp only [sum_const,Nat.nsmul_eq_mul,ps,sum_add_distrib,sum_boole,Nat.cast_id] at h
    have := small P X; omega
  have iq : Independent G Q := by
    intro q hq r hr qr
    let B : Finset V := {q,r}
    have ne := qr.ne
    have sz : B.card=2 := by simp [B,ne]
    have sub : B⊆Q := insert_subset hq (singleton_subset_iff.mpr hr)
    have bs : (Q \ B).card=3 := by rw [card_sdiff_of_subset sub,qs,sz]
    have union : mask G P q ∪ mask G P r ⊆ P := union_subset inter_subset_right inter_subset_right
    have pair := card_le_card union
    rw [card_union_of_disjoint (mask_disjoint G ht P qr),ps] at pair
    have row (z) (hz : z∈Q \ B) : (mask G P z).card≤4+(if z∈L then 1 else 0) := by
      have split := mask_add G z P Q pq
      rw [cov] at split
      have := upper z (qt (mem_sdiff.mp hz).1); omega
    have other := sum_le_sum row
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,bs,sum_boole,Nat.cast_id] at other
    have := small (Q \ B) L
    have both := sum_sdiff sub (f:=fun z => (mask G P z).card)
    have pairSum : (∑ z∈B, (mask G P z).card)=(mask G P q).card+(mask G P r).card := by simp [B,ne]
    rw [pairSum] at both
    omega
  have deg (z) (hz : z∈P∪Q) : 3≤(mask G (P∪Q) z).card := by
    rw [cov] at hz ⊢
    have h := lower z hz
    split at h <;> omega
  have low (z) (hz : z∈P∪Q) (lo : (mask G (P∪Q) z).card≤3) : z∈X := by
    rw [cov] at hz lo; by_contra no
    have h := lower z hz; rw [if_neg no] at h; omega
  rw [← cov] at sep size total ⊢
  exact five_split_cut G ht P Q S X pq sep ps qs nine (by omega) ip iq isS deg low size total.ge

/-- Zero outside deficit suffices for the cut bound at 87 edges with
three degree-nine vertices, for every number of three-attachment rows. -/
theorem three_nines_zero_deficit_87 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    (∑ x∈Sᶜ, (8-G.degree x))=0 → ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  intro S zero
  let A := univ.filter fun x => G.degree x=9
  let T := Sᶜ \ A
  let n (z : V) := (mask G S z).card
  let L := Sᶜ.filter fun z => n z=3
  let X := Sᶜ.filter fun z => n z=5
  by_cases none : L.card=0
  · exact three_nines_zero_profile_87 G sat order mass cap three a da zero none
  by_cases many : 2≤L.card
  · exact three_nines_pair_low_87 G sat order mass cap three a da many
  by_contra bad
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  obtain ⟨twins,_,five⟩ := three_nines_twins_87 G sat order mass cap three bad a ha
  change ∀ b∈A, G.neighborFinset b=S at twins
  change X.card=L.card+∑ z∈Sᶜ, (8-G.degree z) at five
  rw [zero,add_zero] at five
  obtain ⟨ac,ten,parts,rows,size⟩ := three_twin_parts G sat.prop order cap three a da twins
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have range := (three_nines_root_87 G sat order mass cap three bad a da).1
  have profile (z) (hz : z∈T) : (mask G T z).card+n z=8 ∧ 3≤n z ∧ n z≤5 := by
    obtain ⟨outside,other⟩ := mem_sdiff.mp hz
    have ne9 : G.degree z≠9 := fun e => other (mem_filter.mpr ⟨mem_univ _,e⟩)
    have different : G.neighborFinset z≠S := fun eq => ne9
      ((G.card_neighborFinset_eq_degree z).symm.trans ((congrArg card eq).trans nine))
    have low := single_le_sum (f:=fun w => 8-G.degree w) (fun _ _ => Nat.zero_le _) outside
    rw [zero] at low
    have := cap z
    exact ⟨(parts z hz).trans (by omega),range z outside different⟩
  have lower (z) (hz : z∈T) : 4≤(mask G T z).card+(if z∈X then 1 else 0) := by
    have h := profile z hz
    by_cases nz : n z=5
    · rw [if_pos (show z∈X from mem_filter.mpr ⟨(mem_sdiff.mp hz).1,nz⟩)]; omega
    · rw [if_neg (show z∉X from fun e => nz (mem_filter.mp e).2)]; omega
  have upper (z) (hz : z∈T) : (mask G T z).card≤4+(if z∈L then 1 else 0) := by
    have h := profile z hz
    by_cases nz : n z=3
    · rw [if_pos (show z∈L from mem_filter.mpr ⟨(mem_sdiff.mp hz).1,nz⟩)]; omega
    · rw [if_neg (show z∉L from fun e => nz (mem_filter.mp e).2)]; omega
  obtain ⟨u,ul⟩ := card_pos.mp (show 0<L.card by omega)
  have u3 : n u=3 := (mem_filter.mp ul).2
  have ut : u∈T := mem_sdiff.mpr ⟨(mem_filter.mp ul).1,fun ua => by
    have h : n u=9 := by simp [n,mask,twins u ua,nine]
    omega⟩
  have u5 : (mask G T u).card=5 := by have := (profile u ut).1; omega
  have inc : (∑ s∈S, ((mask G T s).card+3))=∑ s∈S, G.degree s := sum_congr rfl rows
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at inc
  have budget := (high_budget_87 G sat.prop order mass cap bad a ha).2
  change (∑ z∈Sᶜ, (8-G.degree z))+70=A.card+∑ s∈S, G.degree s at budget
  rw [zero,show A.card=3 from three] at budget
  have sep : Disjoint T S := disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp h).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  obtain ⟨c,hc⟩ := almost_regular_ten_cut G sat.prop T S L X sep ten nine ind (by omega)
    (by omega) lower upper u u5 size (by omega)
  obtain ⟨f,hf⟩ := restore_three_high G S c three ac
  change lossOn G univ f≤lossOn G (T∪S) c+24 at hf
  exact bad ⟨f,by omega⟩

#print axioms three_nines_zero_deficit_87

/-- A subquartic triangle-free graph on ten vertices with nineteen edges
and an independent five-set has a five-by-five bipartition. Each part has
exactly one unit of shortfall from degree four. -/
private theorem subquartic_nineteen_cut (ht : G.CliqueFree 3) (T S : Finset V)
    (sep : Disjoint T S) (ten : T.card=10) (nine : S.card=9) (isS : Independent G S)
    (cap : ∀ z∈T, (mask G T z).card≤4) (volume : (∑ z∈T, (mask G T z).card)=38)
    (size : ∀ s∈S, (mask G T s).card≤5) (total : (∑ s∈S, (mask G T s).card)=41) :
    ∃ c : V → Bool, lossOn G (T∪S) c≤4 := by
  classical
  have full : ∃ s∈S, (mask G T s).card=5 := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun x hx => show (mask G T x).card≤4 by have := size x hx; have := no x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,nine,total] at h; omega
  obtain ⟨u,_,five⟩ := full
  let P := mask G T u
  let Q := T \ P
  have pt : P⊆T := inter_subset_right
  have qt : Q⊆T := sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp
  have cov : P∪Q=T := union_sdiff_of_subset pt
  have ps : P.card=5 := five
  have qs : Q.card=5 := by dsimp only [Q]; rw [card_sdiff_of_subset pt,ten,ps]
  have ip : Independent G P := fun x hx y hy =>
    neighbor_independent G ht u x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have cross (B C : Finset V) (bc : B∪C=T) (di : Disjoint B C) (ind : Independent G B) (z) (hz : z∈B) :
      (mask G C z).card=(mask G T z).card := by
    have empty : mask G B z=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ind z hz y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    rw [← bc,mask_add G z B C di,empty,card_empty,zero_add]
  have eq := internal_sum G Q P
  rw [sum_congr rfl (cross P Q cov pq ip)] at eq
  have balance := volume
  rw [← cov,sum_union pq] at balance
  rw [cov] at balance
  have fromP : 18≤∑ z∈Q, (mask G P z).card := by
    have bound := sum_le_sum (s:=Q) (fun z hz => cap z (qt hz))
    rw [sum_const,Nat.nsmul_eq_mul,qs] at bound
    omega
  have iq : Independent G Q := by
    intro q hq r hr qr
    let B : Finset V := {q,r}
    have ne := qr.ne
    have sz : B.card=2 := by simp [B,ne]
    have sub : B⊆Q := insert_subset hq (singleton_subset_iff.mpr hr)
    have bs : (Q \ B).card=3 := by rw [card_sdiff_of_subset sub,qs,sz]
    have both := sum_sdiff sub (f:=fun z => (mask G P z).card)
    have pairSum : (∑ z∈B, (mask G P z).card)=(mask G P q).card+(mask G P r).card := by simp [B,ne]
    rw [pairSum] at both
    have pair := card_le_card (show mask G P q ∪ mask G P r ⊆ P from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G ht P qr),ps] at pair
    have row (z) (hz : z∈Q \ B) : (mask G P z).card≤4 := by
      have sp := mask_add G z P Q pq; rw [cov] at sp
      have := cap z (qt (mem_sdiff.mp hz).1); omega
    have rest := sum_le_sum row
    rw [sum_const,Nat.nsmul_eq_mul,bs] at rest
    omega
  rw [sum_congr rfl (cross Q P ((union_comm _ _).trans cov) pq.symm iq)] at eq
  let δ (z : V) := 4-(mask G T z).card
  have account (B : Finset V) (sub : B⊆T) :
      (∑ z∈B, (mask G T z).card)+(∑ z∈B, δ z)=B.card*4 := by
    rw [← sum_add_distrib]
    have each (z) (hz : z∈B) : (mask G T z).card+δ z=4 := by dsimp [δ]; have := cap z (sub hz); omega
    rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul]
  have left := account P pt
  have right := account Q qt
  rw [ps] at left; rw [qs] at right
  have each (z) (hz : z∈P∪Q) : 3≤(mask G (P∪Q) z).card := by
    rw [cov]
    suffices δ z≤1 by dsimp [δ] at this; omega
    rcases mem_union.mp hz with h|h
    · have e := single_le_sum (s:=P) (f:=δ) (fun _ _ => Nat.zero_le _) h; omega
    · have e := single_le_sum (s:=Q) (f:=δ) (fun _ _ => Nat.zero_le _) h; omega
  let X := T.filter fun z => (mask G T z).card≤3
  have xs : X.card≤3 := by
    have row (z) (_ : z∈T) : (if (mask G T z).card≤3 then 1 else 0)≤δ z := by dsimp [δ]; split <;> omega
    have count := sum_le_sum row
    simp only [sum_boole,Nat.cast_id] at count
    change X.card≤∑ z∈T, δ z at count
    have t := account T (Subset.rfl)
    rw [volume,ten] at t; omega
  have low (z) (hz : z∈P∪Q) (lo : (mask G (P∪Q) z).card≤3) : z∈X :=
    mem_filter.mpr ⟨cov ▸ hz,cov ▸ lo⟩
  rw [← cov] at sep size total ⊢
  exact five_split_cut G ht P Q S X pq sep ps qs nine xs ip iq isS each low size (by omega)

/-- Positive deficit gives the two residual volumes directly from the
degree sums. Three-attachment vertices account for the entire deficit,
so the ten ordinary vertices have internal degree at most four. -/
private theorem positive_three_deficit_data (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let T := Sᶜ \ A
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    0<d → (∀ b∈A, G.neighborFinset b=S) ∧ (∀ z∈T, (mask G T z).card≤4) ∧
      (∀ z∈T, (mask G S z).card≤5) ∧
      (∑ z∈T, (mask G T z).card)+2*d=40 ∧ (∑ s∈S, (mask G T s).card)=40+d := by
  classical
  intro A S T d pos
  let n (z : V) := (mask G S z).card
  let δ (z : V) := 8-G.degree z
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  obtain ⟨twins,_,_⟩ := three_nines_twins_87 G sat order mass cap three bad a ha
  change ∀ b∈A, G.neighborFinset b=S at twins
  obtain ⟨ac,ten,parts,rows,_⟩ := three_twin_parts G sat.prop order cap three a da twins
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have root := three_nines_root_87 G sat order mass cap three bad a da
  have low (z) (hz : z∈T) : G.degree z≤8 := by
    have ne : G.degree z≠9 := fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap z; omega
  have range (z) (hz : z∈T) : 3≤n z ∧ n z≤5 := by
    apply root.1 z (mem_sdiff.mp hz).1
    intro eq
    have e := (G.card_neighborFinset_eq_degree z).symm.trans ((congrArg card eq).trans nine)
    have := low z hz; omega
  have residual (z) (hz : z∈T) : (mask G T z).card≤4 := by
    have bounds := range z hz
    have split : (mask G T z).card+n z=G.degree z := parts z hz
    by_cases nz : n z=3
    · have e := root.2.2.2 z (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,nz⟩)
      change d=8-G.degree z at e; omega
    · have := low z hz; omega
  have inc : (∑ s∈S, ((mask G T s).card+3))=∑ s∈S, G.degree s := sum_congr rfl rows
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at inc
  have budget := (high_budget_87 G sat.prop order mass cap bad a ha).2
  change d+70=A.card+∑ s∈S, G.degree s at budget
  rw [show A.card=3 from three] at budget
  have total : (∑ s∈S, (mask G T s).card)=40+d := by omega
  have outside : (∑ x∈T, δ x)=d := by
    have e := sum_sdiff ac (f:=δ)
    have high : (∑ x∈A, δ x)=0 := sum_eq_zero fun x hx => by simp [δ,(mem_filter.mp hx).2]
    change (∑ z∈T, δ z)+(∑ z∈A, δ z)=d at e
    rwa [high,add_zero] at e
  have row (z) (hz : z∈T) : (mask G T z).card+n z+δ z=8 := by
    have tot : (mask G T z).card+n z=G.degree z := parts z hz
    rw [tot]; dsimp [δ]; have := low z hz; omega
  have volume := sum_congr (s₁:=T) rfl row
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show T.card=10 from ten,outside] at volume
  have attachment : (∑ z∈T, n z)=40+d := (internal_sum G T S).trans total
  exact ⟨twins,residual,fun z hz => (range z hz).2,by omega,total⟩

/-- A counterexample in the three-high-vertex 87-edge case must have
the full outside deficit of two. With deficit one, the ten ordinary
vertices induce a subquartic nineteen-edge graph with an independent
five-set, so two attachment deletions suffice before restoring the twins. -/
theorem three_nines_small_deficit_87 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    (∑ x∈Sᶜ, (8-G.degree x))≤1 → ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  intro S small
  by_cases zero : (∑ x∈Sᶜ, (8-G.degree x))=0
  · exact three_nines_zero_deficit_87 G sat order mass cap three a da zero
  have one : (∑ x∈Sᶜ, (8-G.degree x))=1 := by omega
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let T := Sᶜ \ A
  obtain ⟨twins,residual,_,volume,total⟩ := positive_three_deficit_data G sat order mass cap three bad a da
    (by change 0<∑ x∈Sᶜ, (8-G.degree x); omega)
  obtain ⟨ac,ten,_,_,size⟩ := three_twin_parts G sat.prop order cap three a da twins
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  change (∑ z∈T, (mask G T z).card)+2*(∑ x∈Sᶜ, (8-G.degree x))=40 at volume
  change (∑ s∈S, (mask G T s).card)=40+(∑ x∈Sᶜ, (8-G.degree x)) at total
  have fortyOne : (∑ s∈S, (mask G T s).card)=41 := by omega
  have sep : Disjoint T S := disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp h).1
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  obtain ⟨c,hc⟩ := subquartic_nineteen_cut G sat.prop T S sep ten nine ind residual (by omega) size fortyOne
  obtain ⟨f,hf⟩ := restore_three_high G S c three ac
  change lossOn G univ f≤lossOn G (T∪S) c+24 at hf
  exact bad ⟨f,by omega⟩

#print axioms three_nines_small_deficit_87

private theorem volume_union (P Q : Finset V) (di : Disjoint P Q) :
    (∑ x∈P∪Q, (mask G (P∪Q) x).card) =
    (∑ x∈P, (mask G P x).card)+(∑ x∈Q, (mask G Q x).card)+2*(∑ x∈Q, (mask G P x).card) := by
  rw [sum_union di]
  simp only [mask_add G _ P Q di,sum_add_distrib]
  rw [internal_sum G P Q]; omega

private theorem independent_zero (P : Finset V) (ip : Independent G P) :
    (∑ x∈P, (mask G P x).card)=0 := by
  classical
  apply sum_eq_zero; intro x hx
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    ip x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))

/-- Two different independent five-sets in a ten-vertex subquartic graph
with eighteen edges meet in at most one vertex. A common vertex can see
only the complement of their union. -/
private theorem overlap_five_sets (T P R : Finset V) (ten : T.card=10)
    (cap : ∀ z∈T, (mask G T z).card≤4) (vol : (∑ z∈T, (mask G T z).card)=36)
    (pt : P⊆T) (rt : R⊆T) (ps : P.card=5) (rs : R.card=5)
    (ip : Independent G P) (ir : Independent G R) :
    (P=R ∨ (P∩R).card≤1) ∧ (∀ z∈P∩R, (mask G T z).card≤(P∩R).card) := by
  classical
  let U := P∪R
  let D := R \ P
  let O := T \ U
  let j := (P∩R).card
  have ut : U⊆T := union_subset pt rt
  have ot : O⊆T := sdiff_subset
  have splitU : P∪D=U := by ext x; simp only [U,D,mem_sdiff,mem_union]; tauto
  have splitT : U∪O=T := union_sdiff_of_subset ut
  have pd : Disjoint P D := disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  have uo : Disjoint U O := disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  have count := card_union_add_card_inter P R
  change U.card+j=P.card+R.card at count
  have os : O.card=j := by dsimp only [O]; rw [card_sdiff_of_subset ut,ten]; omega
  have ds : D.card=5-j := by
    have e := card_sdiff_add_card_inter R P
    rw [inter_comm R P] at e; change D.card+j=R.card at e; omega
  have bs : (P \ R).card=5-j := by
    have e := card_sdiff_add_card_inter P R; change _+j=P.card at e; omega
  have inside (z) (hz : z∈D) : (mask G P z).card≤5-j := by
    rw [← bs]; apply card_le_card
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun yr =>
      ir z (mem_sdiff.mp hz).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
  have indD : Independent G D := fun x hx y hy => ir x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have uVol := volume_union G P D pd
  rw [splitU,independent_zero G P ip,independent_zero G D indD] at uVol
  have internal := sum_le_sum inside
  rw [sum_const,Nat.nsmul_eq_mul,ds] at internal
  have tVol := volume_union G U O uo
  rw [splitT,vol] at tVol
  have incident := sum_le_sum (s:=O) (fun z hz => cap z (ot hz))
  rw [← splitT] at incident
  simp only [mask_add G _ U O uo,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,os] at incident
  have bound : 18≤(5-j)*(5-j)+4*j := by omega
  have top : j≤5 := (card_le_card (show P∩R⊆P from inter_subset_left)).trans_eq ps
  constructor
  · by_cases eq : j=5
    · have ep : P∩R=P := eq_of_subset_of_card_le inter_subset_left (by change P.card≤j; omega)
      have er : P∩R=R := eq_of_subset_of_card_le inter_subset_right (by change R.card≤j; omega)
      exact Or.inl (ep.symm.trans er)
    · right; change j≤1
      by_contra! no
      rcases (show j=2 ∨ j=3 ∨ j=4 by omega) with h|h|h <;> rw [h] at bound <;> contradiction
  · intro z hz
    rw [show (P∩R).card=O.card from os.symm]; apply card_le_card
    intro y hy
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun h =>
      (mem_union.mp h).elim (fun hp => ip z (mem_inter.mp hz).1 y hp edge)
        (fun hr => ir z (mem_inter.mp hz).2 y hr edge)⟩

/-- Six or more independent five-rows, with at most five through each
vertex, force two complementary rows. Every full row is one of these
two halves. -/
private theorem complementary_five_rows (ht : G.CliqueFree 3) (T S : Finset V)
    (ten : T.card=10) (nine : S.card=9) (cap : ∀ z∈T, (mask G T z).card≤4)
    (vol : (∑ z∈T, (mask G T z).card)=36)
    (cols : ∀ z∈T, (mask G S z).card≤5) (rows : ∀ s∈S, (mask G T s).card≤5)
    (total : (∑ s∈S, (mask G T s).card)=42) :
    ∃ P Q : Finset V, P∪Q=T ∧ Disjoint P Q ∧ Independent G P ∧ Independent G Q ∧
      6≤(S.filter fun s => (mask G T s).card=5).card ∧
      ∀ s∈S, (mask G T s).card=5 → mask G T s=P ∨ mask G T s=Q := by
  classical
  let R (s : V) := mask G T s
  let F := S.filter fun s => (R s).card=5
  have six : 6≤F.card := by
    have single (s) (hs : s∈S) : (R s).card≤4+(if (R s).card=5 then 1 else 0) := by
      have h : (R s).card≤5 := rows s hs
      split <;> omega
    have e := sum_le_sum single
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine,sum_boole,Nat.cast_id] at e
    change (∑ s∈S, (R s).card)≤9*4+F.card at e
    change (∑ s∈S, (R s).card)=42 at total; omega
  have sub (s) : R s⊆T := inter_subset_right
  have ind (s) : Independent G (R s) := fun x hx y hy =>
    neighbor_independent G ht s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have overlap (u) (hu : u∈F) (v) (hv : v∈F) :=
    overlap_five_sets G T (R u) (R v) ten cap vol (sub u) (sub v)
      (mem_filter.mp hu).2 (mem_filter.mp hv).2 (ind u) (ind v)
  have unique {x y} (hx : x∈T) (hy : y∈T) (dx : (mask G T x).card≤1) (dy : (mask G T y).card≤1) : x=y := by
    by_contra ne
    let B : Finset V := {x,y}
    have bt : B⊆T := insert_subset hx (singleton_subset_iff.mpr hy)
    have bs : B.card=2 := by simp [B,ne]
    have outside := sum_le_sum (s:=T \ B) fun z hz => cap z (mem_sdiff.mp hz).1
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset bt,ten,bs] at outside
    have sum := sum_sdiff bt (f:=fun z => (mask G T z).card)
    have pair : (∑ z∈B, (mask G T z).card)=(mask G T x).card+(mask G T y).card := by simp [B,ne]
    rw [pair,vol] at sum; omega
  have miss (z) (hz : z∈T) : ∃ w∈F, z∉R w := by
    by_contra! h
    have covered : F⊆mask G S z := fun w hw => mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp (h w hw)).1).symm,
        (mem_filter.mp hw).1⟩
    have := card_le_card covered; have := cols z hz; omega
  have pair : ∃ u∈F, ∃ v∈F, Disjoint (R u) (R v) := by
    by_contra! no
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<F.card by omega)
    have us : (R u).card=5 := (mem_filter.mp hu).2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<(R u).card by omega)
    obtain ⟨v,hv,pv⟩ := miss p (sub u hp)
    have different : R u≠R v := fun e => pv (e ▸ hp)
    obtain ⟨x,xu,xv⟩ := not_disjoint_iff.mp (no u hu v hv)
    have a := overlap u hu v hv
    have small := a.1.resolve_left different
    have dx := (a.2 x (mem_inter.mpr ⟨xu,xv⟩)).trans small
    obtain ⟨w,hw,xw⟩ := miss x (sub u xu)
    have diff : R u≠R w := fun e => xw (e ▸ xu)
    obtain ⟨y,yu,yw⟩ := not_disjoint_iff.mp (no u hu w hw)
    have b := overlap u hu w hw
    have dy := (b.2 y (mem_inter.mpr ⟨yu,yw⟩)).trans (b.1.resolve_left diff)
    exact xw (unique (sub u xu) (sub u yu) dx dy ▸ yw)
  obtain ⟨u,hu,v,hv,pq⟩ := pair
  have cover : R u∪R v=T := eq_of_subset_of_card_le (union_subset (sub u) (sub v)) (by
    rw [card_union_of_disjoint pq,ten,show (R u).card=5 from (mem_filter.mp hu).2,
      show (R v).card=5 from (mem_filter.mp hv).2])
  refine ⟨R u,R v,cover,pq,ind u,ind v,six,?_⟩
  intro s hs full
  have sf : s∈F := mem_filter.mpr ⟨hs,full⟩
  by_contra! both
  have p := (overlap s sf u hu).1.resolve_left both.1
  have q := (overlap s sf v hv).1.resolve_left both.2
  have d : Disjoint (R s∩R u) (R s∩R v) := pq.mono inter_subset_right inter_subset_right
  have eq : (R s∩R u)∪(R s∩R v)=R s := by rw [← inter_union_distrib_left,cover,inter_eq_left.mpr (sub s)]
  have h := congrArg card eq
  rw [card_union_of_disjoint d] at h
  change (R s).card=5 at full; omega

/-- In the eighteen-edge, forty-two-attachment residual of three high
twins, fifteen undirected edge deletions suffice. The estimate averages
the two choices of which half shares a color with the high vertices. -/
theorem three_twins_eighteen_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ x, G.degree x≤9) (three : (univ.filter (fun x => G.degree x=9)).card=3)
    (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let T := Sᶜ \ A
    (∀ b∈A, G.neighborFinset b=S) →
    (∀ z∈T, (G.neighborFinset z ∩ T).card≤4) →
    (∑ z∈T, (G.neighborFinset z ∩ T).card)=36 →
    (∀ z∈T, (G.neighborFinset z ∩ S).card≤5) →
    (∑ s∈S, (G.neighborFinset s ∩ T).card)=42 →
    ∃ c : V → Bool, lossOn G univ c≤30 := by
  classical
  intro A S T twins subquartic volume cols total
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  obtain ⟨ac,ten,_,_,rows⟩ := three_twin_parts G ht order cap three a da twins
  obtain ⟨P,Q,cov,pq,ip,iq,six,pure⟩ := complementary_five_rows G ht T S ten nine subquartic volume cols rows total
  have clear : Disjoint T A := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have ts : Disjoint T S := disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp h).1
  have aS : Disjoint A S := disjoint_left.mpr fun _ hb => mem_compl.mp (ac hb)
  have isS : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have cover : (T∪A)∪S=univ := by ext x; simp only [T,mem_union,mem_sdiff,mem_compl,mem_univ,iff_true]; tauto
  have orient (B C : Finset V) (equal : B∪C=T) (dj : Disjoint B C)
      (ib : Independent G B) (ic : Independent G C) :
      ∃ c : V → Bool, lossOn G univ c =
        2*∑ s∈S, min ((mask G B s).card+(mask G A s).card) (mask G C s).card := by
    have bt : B⊆T := equal ▸ subset_union_left
    have ct : C⊆T := equal ▸ subset_union_right
    have union : (B∪A)∪C=T∪A := by rw [← equal,union_right_comm]
    have merged : Independent G (B∪A) := by
      have no (b) (hb : b∈A) (z) (hz : z∈B∪A) : ¬G.Adj b z := fun edge => by
        have mem := (G.mem_neighborFinset _ _).mpr edge
        rw [twins b hb] at mem
        exact (mem_union.mp hz).elim (fun h => disjoint_left.mp ts (bt h) mem) (fun h => disjoint_left.mp aS h mem)
      intro x hx y hy edge
      rcases mem_union.mp hx with xb|xa
      · rcases mem_union.mp hy with yb|ya
        · exact ib x xb y yb edge
        · exact no y ya x hx edge.symm
      · exact no x xa y hy edge
    have sep : Disjoint ((B∪A)∪C) S := union ▸ disjoint_union_left.mpr ⟨ts,aS⟩
    obtain ⟨c,h⟩ := split_row_coloring G (B∪A) C S
      (disjoint_union_left.mpr ⟨dj,clear.symm.mono_right ct⟩) sep merged isS
    rw [union,cover,independent_zero G C ic,zero_add] at h
    simpa only [mask_add G _ B A (clear.mono_left bt)] using (show ∃ c, lossOn G univ c =
      2*∑ s∈S, min (mask G (B∪A) s).card (mask G C s).card from ⟨c,h⟩)
  obtain ⟨c,left⟩ := orient P Q cov pq ip iq
  obtain ⟨f,right⟩ := orient Q P ((union_comm _ _).trans cov) pq.symm iq ip
  have charge (s) (hs : s∈S) :
      min ((mask G P s).card+(mask G A s).card) (mask G Q s).card +
      min ((mask G Q s).card+(mask G A s).card) (mask G P s).card +
      (if (mask G T s).card=5 then 2 else 0) ≤ (mask G T s).card := by
    have sum := mask_add G s P Q pq
    rw [cov] at sum
    have ha := card_le_card (show mask G A s⊆A from inter_subset_right)
    change A.card=3 at three
    by_cases full : (mask G T s).card=5
    · rw [if_pos full]
      have empty (B C : Finset V) (dj : Disjoint B C) (ct : C⊆T) (eq : mask G T s=B) : mask G C s=∅ :=
        eq_empty_iff_forall_notMem.mpr fun z h => disjoint_left.mp dj
          (eq ▸ mem_inter.mpr ⟨(mem_inter.mp h).1,ct (mem_inter.mp h).2⟩) (mem_inter.mp h).2
      rcases pure s hs full with h|h
      · have no := empty P Q pq (cov ▸ subset_union_right) h
        rw [no,card_empty] ; omega
      · have no := empty Q P pq.symm (cov ▸ subset_union_left) h
        rw [no,card_empty] ; omega
    · rw [if_neg full]; omega
  have cost := sum_le_sum charge
  simp only [sum_add_distrib,sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero] at cost
  change (∑ s∈S, (mask G T s).card)=42 at total
  by_cases good : lossOn G univ c≤30
  · exact ⟨c,good⟩
  · exact ⟨f,by omega⟩

#print axioms three_twins_eighteen_cut

/-- The 87-edge cut bound for exactly three vertices of degree nine. -/
theorem three_nines_87 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (three : (univ.filter (fun x => G.degree x=9)).card=3) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by change A.card=3 at three; omega)
  have da : G.degree a=9 := (mem_filter.mp ha).2
  let S := G.neighborFinset a
  let T := Sᶜ \ A
  let d := ∑ x∈Sᶜ, (8-G.degree x)
  have bound : d≤2 := (three_nines_twins_87 G sat order mass cap three bad a ha).2.1
  have two : d=2 := by
    by_contra diff
    exact bad (three_nines_small_deficit_87 G sat order mass cap three a da (show d≤1 by omega))
  obtain ⟨twins,capT,cols,volume,total⟩ := positive_three_deficit_data G sat order mass cap three bad a da
    (show 0<d by omega)
  change (∑ z∈T, (mask G T z).card)+2*d=40 at volume
  change (∑ s∈S, (mask G T s).card)=40+d at total
  obtain ⟨c,h⟩ := three_twins_eighteen_cut G sat.prop order cap three a da twins capT
    (show (∑ z∈T, (mask G T z).card)=36 by omega) cols (show (∑ s∈S, (mask G T s).card)=42 by omega)
  exact bad ⟨c,by omega⟩

#print axioms three_nines_87

/-- An independent set containing every degree-nine vertex has size at
most eight in an 87-edge cut obstruction. -/
theorem high_independent_extension_87 (order : Fintype.card V=22) (mass : G.edgeFinset.card=87)
    (cap : ∀ x, G.degree x≤9) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (I : Finset V) (contains : univ.filter (fun x => G.degree x=9) ⊆ I)
    (ind : ∀ x∈I, ∀ y∈I, ¬G.Adj x y) : I.card≤8 := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let δ (z : V) := 8-G.degree z
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have both := sum_add_sum_compl A δ
  have ds := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at ds
  rw [sum_eq_zero (s:=A) (fun x hx => show δ x=0 by simp [δ,(da x).mp hx]),zero_add] at both
  have sub := sum_le_univ_sum_of_nonneg (s:=I) (f:=δ) (fun _ => Nat.zero_le _)
  have row (x) (_ : x∈I) : G.degree x+δ x=8+(if x∈A then 1 else 0) := by
    dsimp only [δ]; split
    · rename_i h; rw [(da x).mp h]
    · rename_i h; have h' := (da x).not.mp h; have := cap x; omega
  have e := sum_congr rfl row
  have whole : I.filter (fun x => x∈A)=A := by ext z; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨contains h,h⟩⟩
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,whole] at e
  have weight := independent_weight_87 G mass bad I ind
  omega

/-- At 87 edges, four or more degree-nine vertices with identical open
neighborhoods always admit the seventeen-deletion cut. -/
theorem many_high_twins_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (many : 4≤(univ.filter (fun x => G.degree x=9)).card) (a : V) (da : G.degree a=9)
    (twins : ∀ b∈univ.filter (fun x => G.degree x=9), G.neighborFinset b=G.neighborFinset a) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let S := G.neighborFinset a
  let T := Sᶜ \ A
  change ∀ b∈A, G.neighborFinset b=S at twins
  change 4≤A.card at many
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have co : Sᶜ.card=13 := by rw [card_compl,order,nine]
  have ac : A⊆Sᶜ := fun b hb => mem_compl.mpr fun bs =>
    G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp ((twins b hb).symm ▸ bs))
  have atc := card_le_card ac
  rw [co] at atc
  have tc : T.card=13-A.card := by dsimp only [T]; rw [card_sdiff_of_subset ac,co]
  have dis : Disjoint T A := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have isS : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have mixed (b) (hb : b∈A) (z) (hz : z∈T) : ¬G.Adj b z := fun edge =>
    mem_compl.mp (mem_sdiff.mp hz).1 (twins b hb ▸ (G.mem_neighborFinset _ _).mpr edge)
  have limit (x : V) : A.card+(mask G T x).card≤8 := by
    have ind : Independent G (A∪mask G T x) := by
      intro b hb z hz edge
      rcases mem_union.mp hb with h|h <;> rcases mem_union.mp hz with k|k
      · exact ia b h z k edge
      · exact mixed b h z (mem_inter.mp k).2 edge
      · exact mixed z k b (mem_inter.mp h).2 edge.symm
      · exact neighbor_independent G ht x b z (mem_inter.mp h).1 (mem_inter.mp k).1 edge
    have e := high_independent_extension_87 G order mass cap bad _ subset_union_left ind
    rwa [card_union_of_disjoint (dis.symm.mono_right (show mask G T x⊆T from inter_subset_right))] at e
  have whole : T∪A=Sᶜ := sdiff_union_of_subset ac
  have rem := volume_union G T A dis
  have no (x) (hx : x∈A) : (mask G T x).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    mixed x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  rw [whole,independent_zero G A ia,sum_eq_zero no] at rem
  have vol := volume_union G Sᶜ S disjoint_compl_left
  have row (s) (hs : s∈S) : (mask G Sᶜ s).card=G.degree s := by
    have sub : G.neighborFinset s ⊆ Sᶜ := fun y hy => mem_compl.mpr fun ys => isS s hs y ys ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  have unr (x : V) : (mask G univ x).card=G.degree x := by simp [mask]
  rw [show Sᶜ∪S=univ from (union_comm _ _).trans (Finset.union_compl S),independent_zero G S isS,sum_congr rfl row,rem,sum_congr rfl (fun x _ => unr x),
    G.sum_degrees_eq_twice_card_edges,mass] at vol
  have w := independent_weight_87 G mass bad S isS
  have floor : 36≤∑ x∈T, (mask G T x).card := by omega
  have maxT (x) (_ : x∈T) : (mask G T x).card≤4 := by have := limit x; omega
  have ceiling := sum_le_sum maxT
  rw [sum_const,Nat.nsmul_eq_mul] at ceiling
  have nineT : T.card=9 := by omega
  have reg (x) (hx : x∈T) : (mask G T x).card=4 := by
    by_contra ne
    have h := sum_lt_sum maxT ⟨x,hx,lt_of_le_of_ne (maxT x hx) ne⟩
    rw [sum_const,Nat.nsmul_eq_mul,nineT] at h; omega
  exact no_four_regular_nine G ht T nineT reg

#print axioms high_independent_extension_87
#print axioms many_high_twins_87

private theorem four_high_twins_lower (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (four : (univ.filter (fun x => G.degree x=9)).card=4) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∀ a∈A, 2≤(A.filter (fun b => G.neighborFinset b=G.neighborFinset a)).card := by
  classical
  intro A a ha
  let S := G.neighborFinset a
  let n (x : V) := (mask G S x).card
  let C := A.filter fun b => G.neighborFinset b=S
  let H := Sᶜ.filter fun x => 5≤n x
  let U := Sᶜ.filter fun x => n x=6
  let L := Sᶜ.filter fun x => n x=3
  let d := ∑ x∈Sᶜ, (8-G.degree x)
  let w := ∑ x∈S, G.degree x
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have thirteen : Sᶜ.card=13 := by rw [card_compl,order,nine]
  obtain ⟨wu,bal⟩ := high_budget_87 G sat.prop order mass cap bad a ha
  rw [four] at bal; change d+70=4+w at bal; change w≤69 at wu
  obtain ⟨lower,_,_,_,six⟩ := three_four_switch_87 G sat order mass cap four.le bad a ((da a).mp ha)
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x=S)=C := high_twins_eq G ia da ha
  have nineRow (x) (same : G.neighborFinset x=S) : n x=9 := by simp [n,mask,same,nine]
  have inc := internal_sum G Sᶜ S
  have row (x) (hx : x∈S) : (mask G Sᶜ x).card=G.degree x := by
    have sub : G.neighborFinset x⊆Sᶜ := fun y hy => mem_compl.mpr fun ys =>
      neighbor_independent G sat.prop a x y hx ys ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  rw [sum_congr rfl row] at inc; change (∑ x∈Sᶜ, n x)=w at inc
  have tally (x) (hx : x∈Sᶜ) : n x+(if n x=3 then 1 else 0) =
      4+(if 5≤n x then 1 else 0)+(if n x=6 then 1 else 0)+(if G.neighborFinset x=S then 4 else 0) := by
    by_cases same : G.neighborFinset x=S
    · simp [same,nineRow x same]
    · have l : 3≤n x := lower x hx
      have h : n x≤6 := by by_contra! big; have e : n x=6 := (six x hx same big.le).1; omega
      rcases (show n x=3 ∨ n x=4 ∨ n x=5 ∨ n x=6 by omega) with e|e|e|e <;> simp [same,e]
  have counts := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_ite,sum_const,Nat.nsmul_eq_mul,thirteen,mul_zero,add_zero,eqC] at counts
  change w+L.card=13*4+H.card+U.card+C.card*4 at counts
  have sub (B : Finset V) (bh : B⊆Sᶜ) : (∑ x∈B, (8-G.degree x))≤d :=
    sum_le_sum_of_subset (f:=fun x => 8-G.degree x) bh
  have cost (x) (hx : x∈U) : 8-G.degree x=1 := by
    have n6 : n x=6 := (mem_filter.mp hx).2
    have diff : G.neighborFinset x≠S := fun e => by have := nineRow x e; omega
    rw [(six x (mem_filter.mp hx).1 diff n6.ge).2.1]
  have ud := sub U (filter_subset _ _)
  rw [sum_congr rfl cost,sum_const,Nat.nsmul_eq_mul,mul_one] at ud
  have ih : Independent G H := by
    intro x hx y hy xy
    have e := card_le_card (show mask G S x∪mask G S y⊆S from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at e
    change n x+n y≤9 at e
    have l : 5≤n x := (mem_filter.mp hx).2
    have r : 5≤n y := (mem_filter.mp hy).2; omega
  have weight := independent_weight_87 G mass bad H ih
  have floor := sum_le_sum (s:=H) (fun (x : V) _ => show 8≤G.degree x+(8-G.degree x) by omega)
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have hd := sub H (filter_subset _ _)
  change 2≤C.card; omega

/-- An 87-edge four-high counterexample has exactly two different high
neighborhoods, each belonging to a pair of twins. Their intersection has
four or five vertices. -/
theorem four_nines_two_pairs_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (four : (univ.filter (fun x => G.degree x=9)).card=4) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∀ a∈A, ∃ b∈A, let S := G.neighborFinset a
                    let R := G.neighborFinset b
                    S≠R ∧ (A.filter (fun x => G.neighborFinset x=S)).card=2 ∧
                    (A.filter (fun x => G.neighborFinset x=R)).card=2 ∧
                    (∀ x∈A, G.neighborFinset x=S ∨ G.neighborFinset x=R) ∧
                    ((R∩S).card=4 ∨ (R∩S).card=5) := by
  classical
  intro A a ha
  let C (z : V) := A.filter fun x => G.neighborFinset x=G.neighborFinset z
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have diff : ∃ b∈A, G.neighborFinset a≠G.neighborFinset b := by
    by_contra! all
    exact bad (many_high_twins_87 G sat.prop order mass cap four.ge a ((da a).mp ha) (fun x hx => (all x hx).symm))
  obtain ⟨b,hb,ne⟩ := diff
  have dis : Disjoint (C a) (C b) := disjoint_left.mpr fun x xa xb => ne ((mem_filter.mp xa).2.symm.trans (mem_filter.mp xb).2)
  have sub : C a∪C b⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have limit := card_le_card sub
  rw [card_union_of_disjoint dis] at limit
  have lower := four_high_twins_lower G sat order mass cap four bad
  have l : 2≤(C a).card := lower a ha
  have r : 2≤(C b).card := lower b hb
  change A.card=4 at four
  have pa : (C a).card=2 := by omega
  have pb : (C b).card=2 := by omega
  have cover : C a∪C b=A := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis]; omega)
  refine ⟨b,hb,ne,pa,pb,?_,?_⟩
  · intro x hx
    have h : x∈C a∪C b := cover.symm ▸ hx
    rcases mem_union.mp h with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  let S := G.neighborFinset a
  let n (x : V) := (G.neighborFinset x ∩ S).card
  have outside (x) (hx : x∈A) : x∈Sᶜ := mem_compl.mpr fun h => ia a ha x hx ((G.mem_neighborFinset _ _).mp h)
  obtain ⟨lo,_,clique,_,six⟩ := three_four_switch_87 G sat order mass cap four.le bad a ((da a).mp ha)
  have low : 3≤n b := lo b (outside b hb)
  have hi : n b≤5 := by
    by_contra! big
    have := (six b (outside b hb) ne.symm big).2.1
    have := (da b).mp hb; omega
  have n3 : n b≠3 := by
    intro three
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1<(C b).card by omega)
    have inL (z) (hz : z∈C b) : z∈Sᶜ.filter (fun t => n t=3) := mem_filter.mpr
      ⟨outside z (mem_filter.mp hz).1,by change (G.neighborFinset z ∩ S).card=3; rw [(mem_filter.mp hz).2]; exact three⟩
    exact ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (clique x (inL x hx) y (inL y hy) xy)
  change n b=4 ∨ n b=5; omega

#print axioms four_nines_two_pairs_87

private theorem twin_pair_side_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (four : (univ.filter (fun x => G.degree x=9)).card=4) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let P := S \ R
    let Q := R \ S
    let K := (S∪R)ᶜ \ A
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    (A.filter (fun x => G.neighborFinset x=R)).card=2 →
      d+15≤4*(R∩S).card ∧ (∀ z∈K, d+G.degree z+15≤4*(R∩S).card+2*(mask G S z).card) ∧
      (∀ z∈K, 3≤(mask G S z).card) ∧
      ∀ z, Q.card≤3+(mask G Q z).card → (mask G P z).card≤1 := by
  classical
  intro A S R P Q K d two
  let C := A.filter fun x => G.neighborFinset x=R
  let w := ∑ x∈S, G.degree x
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have cz (x) (hx : x∈C) := (mem_filter.mp hx).1
  have ic : Independent G C := fun x hx y hy => ia x (cz x hx) y (cz y hy)
  have sep : Disjoint S C := disjoint_left.mpr fun x sx cx => ia a ha x (cz x cx) ((G.mem_neighborFinset _ _).mp sx)
  have deg (x) (hx : x∈C) : G.degree x=9 := (mem_filter.mp (cz x hx)).2
  have row (x) (hx : x∈C) : (mask G S x).card=(R∩S).card := by simp only [mask,(mem_filter.mp hx).2]
  have weight : (∑ x∈C, G.degree x)=18 := by rw [sum_congr rfl deg,sum_const,Nat.nsmul_eq_mul,show C.card=2 from two]
  have tot : (∑ x∈C, (mask G S x).card)=2*(R∩S).card := by rw [sum_congr rfl row,sum_const,Nat.nsmul_eq_mul,show C.card=2 from two]
  have gain (B : Finset V) (sep : Disjoint S B) (ind : Independent G B) :
      w+(∑ x∈B, G.degree x)≤69+2*(∑ x∈B, (mask G S x).card) := by
    have e := transfer G S B sep isS ind
    have loss : 34<lossOn G univ (fun x => decide (x∈S∪B)) := by by_contra! good; exact bad ⟨_,good⟩
    change _+2*(w+_)=2*G.edgeFinset.card+4*_ at e; omega
  have bal := (high_budget_87 G sat.prop order mass cap bad a ha).2
  rw [four] at bal; change d+70=4+w at bal
  have rootA := three_four_switch_87 G sat order mass cap four.le bad a da
  have rootB := three_four_switch_87 G sat order mass cap four.le bad b db
  refine ⟨?_,?_,?_,?_⟩
  · have e := gain C sep ic; rw [weight,tot] at e; omega
  · intro z hz
    have out := mem_compl.mp (mem_sdiff.mp hz).1
    have zc : z∉C := fun h => (mem_sdiff.mp hz).2 (cz z h)
    have no (x) (hx : x∈C) : ¬G.Adj x z := fun adj =>
      out (mem_union_right _ ((mem_filter.mp hx).2 ▸ (G.mem_neighborFinset _ _).mpr adj))
    have ib : Independent G (insert z C) := by
      intro x hx y hy
      rcases mem_insert.mp hx with ex|hx <;> rcases mem_insert.mp hy with ey|hy
      · rw [ex,ey]; exact G.loopless.irrefl _
      · rw [ex]; exact fun h => no y hy h.symm
      · rw [ey]; exact no x hx
      · exact ic x hx y hy
    have e := gain (insert z C) (disjoint_left.mpr fun x sx h => (mem_insert.mp h).elim
      (fun eq => out (mem_union_left _ (eq ▸ sx))) (disjoint_left.mp sep sx)) ib
    rw [sum_insert zc,sum_insert zc,weight,tot] at e; omega
  · intro z hz
    exact rootA.1 z (mem_compl.mpr fun h => mem_compl.mp (mem_sdiff.mp hz).1 (mem_union_left _ h))
  · intro z large
    have low (p) (hp : p∈mask G P z) : p∈Rᶜ.filter (fun x => (G.neighborFinset x∩R).card=3) := by
      have pP := (mem_inter.mp hp).2
      have outside := mem_compl.mpr (mem_sdiff.mp pP).2
      have lo : 3≤(mask G R p).card := rootB.1 p outside
      have sub : mask G R p⊆Q := fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun ys =>
        isS p (mem_sdiff.mp pP).1 y ys ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
      have di : Disjoint (mask G R p) (mask G Q z) := (mask_disjoint G sat.prop R
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1).symm).mono_right
          (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
      have e := card_le_card (show mask G R p ∪ mask G Q z ⊆Q from union_subset sub inter_subset_right)
      rw [card_union_of_disjoint di] at e
      exact mem_filter.mpr ⟨outside,show (mask G R p).card=3 by omega⟩
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact isS x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_sdiff.mp (mem_inter.mp hy).2).1
      (rootB.2.2.1 x (low x hx) y (low y hy) ne)

private theorem volume_peel (D T : Finset V) (di : Disjoint D T) :
    (∑ z∈D∪T, (mask G (D∪T) z).card)+(∑ z∈T, (mask G T z).card)=
    (∑ z∈D, (mask G D z).card)+2*(∑ z∈T, (mask G (D∪T) z).card) := by
  rw [volume_union G D T di]
  simp only [mask_add G _ D T di,sum_add_distrib]
  omega

set_option maxHeartbeats 600000 in
/-- A maximal triangle-free graph on 22 vertices with 87 edges, maximum
degree nine and exactly four vertices of that degree has a cut losing at
most seventeen undirected edges. -/
theorem four_nines_87 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (four : (univ.filter (fun x => G.degree x=9)).card=4) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  change A.card=4 at four
  have degA (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have low (x) (hx : x∉A) : G.degree x≤8 := by
    have h := cap x
    have n : G.degree x≠9 := fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩); omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨b,hb,_,ca,cb,pairs,overlap⟩ := four_nines_two_pairs_87 G sat order mass cap four bad a ha
  let S := G.neighborFinset a
  let R := G.neighborFinset b
  let F := S∩R
  let P := S\R
  let Q := R\S
  let W := S∪R
  let K := Wᶜ\A
  let d (U : Finset V) := ∑ z∈Uᶜ, (8-G.degree z)
  let n (U : Finset V) (z : V) := (mask G U z).card
  have flip : R∩S=F := inter_comm R S
  change (R∩S).card=4 ∨ (R∩S).card=5 at overlap
  rw [flip] at overlap
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans (degA a ha)
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans (degA b hb)
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have indS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have indR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have hW (x) (hx : x∈A) : G.neighborFinset x⊆W := by
    rcases pairs x hx with e|e
    · rw [e]; exact subset_union_left
    · rw [e]; exact subset_union_right
  have aOutside : A⊆Wᶜ := fun x hx => mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun hs => ia a ha x hx ((G.mem_neighborFinset _ _).mp hs))
    (fun hr => ia b hb x hx ((G.mem_neighborFinset _ _).mp hr))
  have noKA (z) (hz : z∈K) (x) (hx : x∈A) : ¬ G.Adj z x := fun e =>
    mem_compl.mp (mem_sdiff.mp hz).1 (hW x hx ((G.mem_neighborFinset _ _).mpr e.symm))
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  have kp : F.card+P.card=9 := (card_union_of_disjoint cs).symm.trans ((congrArg card splitS).trans s9)
  have kq : F.card+Q.card=9 := (card_union_of_disjoint cr).symm.trans ((congrArg card splitR).trans r9)
  have kk : K.card=F.card := by
    have w := card_union_add_card_inter S R
    change W.card+F.card=S.card+R.card at w
    rw [show K.card=Wᶜ.card-A.card from card_sdiff_of_subset aOutside,card_compl,order,four]; omega
  have ns (z) : n S z=n F z+n P z := splitS ▸ mask_add G z F P cs
  have nr (z) : n R z=n F z+n Q z := splitR ▸ mask_add G z F Q cr
  have nw (z) : n W z=n F z+n P z+n Q z := by
    have h : n W z=n S z+n Q z := splitW ▸ mask_add G z S Q cw
    rw [ns z] at h; exact h
  have sides := twin_pair_side_87 G sat order mass cap four bad a b (degA a ha) (degA b hb) cb
  change d S+15≤4*(R∩S).card ∧ (∀ z∈K, d S+G.degree z+15≤4*(R∩S).card+2*n S z) ∧
    (∀ z∈K, 3≤n S z) ∧ ∀ z, Q.card≤3+n Q z → n P z≤1 at sides
  rw [flip] at sides
  have sides' := twin_pair_side_87 G sat order mass cap four bad b a (degA b hb) (degA a ha) ca
  change d R+15≤4*F.card ∧ (∀ z∈(R∪S)ᶜ\A, d R+G.degree z+15≤4*F.card+2*n R z) ∧
    (∀ z∈(R∪S)ᶜ\A, 3≤n R z) ∧ ∀ z, P.card≤3+n P z → n Q z≤1 at sides'
  rw [union_comm R S] at sides'
  obtain ⟨ds,mvS,minS,smallP⟩ := sides
  obtain ⟨dr,mvR,minR,smallQ⟩ := sides'
  have disRows (U : Finset V) {x y} (xy : G.Adj x y) : n U x+n U y≤U.card := by
    rw [show n U x+n U y=(mask G U x∪mask G U y).card from (card_union_of_disjoint (mask_disjoint G sat.prop U xy)).symm]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have adjK : ∃ x∈K, ∃ y∈K, G.Adj x y := by
    by_contra! independent
    have fHigh (f) (hf : f∈F) : A∪K⊆G.neighborFinset f := by
      intro x hx
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hx with hx|hx
      · apply SimpleGraph.Adj.symm
        apply (G.mem_neighborFinset _ _).mp
        rcases pairs x hx with e|e
        · rw [e]; exact (mem_inter.mp hf).1
        · rw [e]; exact (mem_inter.mp hf).2
      · have fW : f∈W := mem_union_left _ (mem_inter.mp hf).1
        have diff : f≠x := fun e => mem_compl.mp (mem_sdiff.mp hx).1 (e ▸ fW)
        by_contra no
        obtain ⟨B,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat diff no
        have one : B.card=1 := by have c := cx.2; rw [card_insert_of_notMem ix] at c; omega
        obtain ⟨z,rfl⟩ := card_eq_one.mp one
        have fz : G.Adj f z := cx.1 (by simp) (by simp) (by simpa using ix)
        have xz : G.Adj x z := cy.1 (by simp) (by simp) (by simpa using iy)
        have out : z∉W := fun h => (mem_union.mp h).elim
          (fun hs => indS f (mem_inter.mp hf).1 z hs fz) (fun hr => indR f (mem_inter.mp hf).2 z hr fz)
        exact independent x hx z (mem_sdiff.mpr ⟨mem_compl.mpr out,fun h => noKA x hx z h xz⟩) xz
    have floor (f) (hf : f∈F) : 4+F.card≤G.degree f := by
      have h := card_le_card (fHigh f hf)
      rw [card_union_of_disjoint (disjoint_left.mpr fun x hx hk => (mem_sdiff.mp hk).2 hx),four,kk,G.card_neighborFinset_eq_degree] at h
      exact h
    obtain ⟨f,hf⟩ := card_pos.mp (show 0<F.card by omega)
    have l := floor f hf
    have notA (z) (hz : z∈S) : z∉A := fun h => mem_compl.mp (aOutside h) (mem_union_left _ hz)
    have l' := low f (notA f (mem_inter.mp hf).1)
    have m4 : F.card=4 := by omega
    have zero : (∑ z∈F, (8-G.degree z))=0 := sum_eq_zero fun z hz => by have := floor z hz; omega
    have one : (∑ z∈P, (8-G.degree z))≤d R :=
      sum_le_sum_of_subset (f:=fun z => 8-G.degree z) (fun _ hp => mem_compl.mpr (mem_sdiff.mp hp).2)
    have addD := sum_union (f:=fun z => 8-G.degree z) cs
    rw [splitS,zero,zero_add] at addD
    have sum := sum_congr (s₁:=S) rfl (fun x hx => Nat.sub_add_cancel (low x (notA x hx)))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,s9] at sum
    have weight := (high_budget_87 G sat.prop order mass cap bad a ha).1
    change (∑ x∈S, G.degree x)≤69 at weight
    omega
  have m5 : F.card=5 := by
    rcases overlap with m|m
    · exfalso
      have all (z) (hz : z∈K) : 3≤n F z := by
        have oz := mem_compl.mp (mem_sdiff.mp hz).1
        have cost (U : Finset V) (hu : U⊆W) : 8-G.degree z≤d U :=
          single_le_sum (f:=fun t => 8-G.degree t) (fun _ _ => Nat.zero_le _) (mem_compl.mpr fun h => oz (hu h))
        have s := mvS z hz; have r := mvR z hz
        have es := ns z; have er := nr z
        have cs' := cost S subset_union_left; have cr' := cost R subset_union_right
        by_contra! less
        have q : Q.card≤3+n Q z := by omega
        have p := smallP z q
        omega
      obtain ⟨x,hx,y,hy,xy⟩ := adjK
      have u := disRows F xy
      have v := all x hx; have v' := all y hy; omega
    · exact m
  have pc : P.card=4 := by omega
  have qc : Q.card=4 := by omega
  have centre : ∃ x∈K, ∃ y∈K, G.Adj x y ∧ n F x≤2 := by
    obtain ⟨x,hx,y,hy,xy⟩ := adjK
    have bound := disRows F xy
    by_cases fx : n F x≤2
    · exact ⟨x,hx,y,hy,xy,fx⟩
    · exact ⟨y,hy,x,hx,xy.symm,by omega⟩
  obtain ⟨x,hx,y,hy,xy,fx⟩ := centre
  have sx := minS x hx
  have rx := minR x hx
  have es := ns x; have er := nr x
  have px := smallP x (by omega)
  have qx := smallQ x (by omega)
  have wp : n P x=1 := by omega
  have wq : n Q x=1 := by omega
  have wx : n W x=4 := by have := nw x; omega
  have wy : n W y≤6 := by
    have f := disRows F xy; have p := disRows P xy; have q := disRows Q xy
    have w := nw y
    by_cases ep : n P y=0
    · omega
    · have qq := smallQ y (by omega)
      by_cases eq : n Q y=0
      · omega
      · have pp := smallP y (by omega); omega
  let v (U : Finset V) := ∑ z∈U, n U z
  have boundW : v W≤30 := by
    have sq : Independent G Q := fun z hz t ht => indR z (mem_sdiff.mp hz).1 t (mem_sdiff.mp ht).1
    have sum := volume_union G S Q cw
    rw [splitW,independent_zero G S indS,independent_zero G Q sq] at sum
    have eqq (q) (hq : q∈Q) : n S q=n P q := by
      have e := ns q
      have em : mask G F q=∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
        indR q (mem_sdiff.mp hq).1 z (mem_inter.mp (mem_inter.mp hz).2).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
      have z : n F q=0 := by simp [n,em]
      omega
    obtain ⟨p0,hp0⟩ := card_pos.mp (show 0<(mask G P x).card from by change 0<n P x; omega)
    obtain ⟨q0,hq0⟩ := card_pos.mp (show 0<(mask G Q x).card from by change 0<n Q x; omega)
    have pn : p0∉mask G P q0 := fun h =>
      neighbor_independent G sat.prop x q0 p0 (mem_inter.mp hq0).1 (mem_inter.mp hp0).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have strict : n P q0<4 := by
      have h : mask G P q0⊆P := inter_subset_right
      have neq : mask G P q0≠P := fun e => pn (by rw [e]; exact (mem_inter.mp hp0).2)
      exact (card_lt_card (ssubset_of_subset_of_ne h neq)).trans_eq pc
    have upper (q) (_ : q∈Q) : n P q≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset q) (s₂:=P))).trans_eq pc
    have lt := sum_lt_sum upper ⟨q0,(mem_inter.mp hq0).2,strict⟩
    rw [sum_const,Nat.nsmul_eq_mul,qc] at lt
    change v W=0+0+2*(∑ q∈Q, n S q) at sum
    rw [sum_congr rfl eqq] at sum
    change v W=0+0+2*(∑ q∈Q, n P q) at sum
    change (∑ q∈Q, n P q)<4*4 at lt
    omega
  have disWK : Disjoint W K := disjoint_left.mpr fun z zw zk => mem_compl.mp (mem_sdiff.mp zk).1 zw
  have disUA : Disjoint (W∪K) A := disjoint_left.mpr fun z zu za => (mem_union.mp zu).elim
    (mem_compl.mp (aOutside za)) (fun zk => (mem_sdiff.mp zk).2 za)
  have cover : (W∪K)∪A=univ := by
    ext z
    simp only [K,mem_union,mem_sdiff,mem_compl,mem_univ,iff_true]
    tauto
  have volU : v (W∪K)=102 := by
    have h := volume_peel G (W∪K) A disUA
    rw [cover,independent_zero G A ia] at h
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at h
    rw [sum_congr rfl degA,sum_const,Nat.nsmul_eq_mul,four] at h
    change 2*87+0=v (W∪K)+2*(4*9) at h
    omega
  let B := K.erase x
  let D := W∪{x}
  have b4 : B.card=4 := by rw [show B.card=K.card-1 from card_erase_of_mem hx]; omega
  have by' : y∈B := mem_erase.mpr ⟨xy.ne.symm,hy⟩
  have xout : x∉W := mem_compl.mp (mem_sdiff.mp hx).1
  have dwx : Disjoint W {x} := disjoint_singleton_right.mpr xout
  have dsb : Disjoint D B := disjoint_left.mpr fun z zd zb => (mem_union.mp zd).elim
    (fun zw => disjoint_left.mp disWK zw (mem_erase.mp zb).2)
    (fun hs => (mem_erase.mp zb).1 (mem_singleton.mp hs))
  have covB : D∪B=W∪K := by
    ext z
    simp only [D,B,mem_union,mem_singleton,mem_erase]
    by_cases e : z=x
    · subst z; simp [hx]
    · simp [e]
  have bdD : v D≤38 := by
    have h := volume_union G W {x} dwx
    have i : Independent G {x} := by
      intro z hz t ht
      rw [mem_singleton.mp hz,mem_singleton.mp ht]; exact G.loopless.irrefl _
    rw [independent_zero G {x} i,sum_singleton] at h
    change v D=v W+0+2*n W x at h
    omega
  have allN (z) (hz : z∈K) : n (W∪K) z=G.degree z := by
    have sub : G.neighborFinset z⊆W∪K := by
      intro t ht
      have h : t∈(W∪K)∪A := cover.symm ▸ mem_univ t
      exact (mem_union.mp h).resolve_right fun ha' => noKA z hz t ha' ((G.mem_neighborFinset _ _).mp ht)
    simp [n,mask,inter_eq_left.mpr sub]
  have sum := volume_peel G D B dsb
  rw [covB] at sum
  change v (W∪K)+v B=v D+2*(∑ z∈B, n (W∪K) z) at sum
  rw [volU,sum_congr rfl (fun z hz => allN z (mem_erase.mp hz).2)] at sum
  change 102+v B=v D+2*(∑ z∈B, G.degree z) at sum
  have upper (z) (hz : z∈B) : G.degree z≤8 := low z (mem_sdiff.mp (mem_erase.mp hz).2).2
  have maxSum := sum_le_sum upper
  rw [sum_const,Nat.nsmul_eq_mul,b4] at maxSum
  have emptyB : v B=0 := by omega
  have dy : G.degree y=8 := by
    by_contra ne
    have l := sum_lt_sum upper ⟨y,by',lt_of_le_of_ne (upper y by') ne⟩
    rw [sum_const,Nat.nsmul_eq_mul,b4] at l
    omega
  have noB := single_le_sum (f:=fun z => n B z) (fun _ _ => Nat.zero_le _) by'
  change n B y≤v B at noB
  have inD := mask_add G y W {x} dwx
  have all := mask_add G y D B dsb
  rw [covB] at all
  change n D y=n W y+n {x} y at inD
  change n (W∪K) y=n D y+n B y at all
  have one : n {x} y≤1 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset y) (s₂:={x}))).trans_eq (card_singleton x)
  rw [allN y hy] at all
  omega

#print axioms four_nines_87

/-- In a triangle-free nine-set spanning at least eighteen edges, the
neighborhoods of the endpoints of some edge partition the entire set. -/
private theorem dense_nine_split (ht : G.CliqueFree 3) (T : Finset V) (nine : T.card=9)
    (dense : 36≤∑ z∈T, (mask G T z).card) :
    ∃ x∈T, ∃ y∈T, G.Adj x y ∧ mask G T x ∪ mask G T y=T := by
  classical
  let N := mask G T
  let d (x : V) := (N x).card
  change 36≤∑ z∈T, d z at dense
  by_contra! fail
  have edgeBound (x) (hx : x∈T) (y) (hy : y∈N x) : d x+d y≤8 := by
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have ne : N x∪N y≠T := fail x hx y (mem_inter.mp hy).2 adj
    have h := card_lt_card (ssubset_of_subset_of_ne (union_subset inter_subset_right inter_subset_right) ne)
    change (mask G T x ∪ mask G T y).card<T.card at h
    rw [card_union_of_disjoint (mask_disjoint G ht T adj),nine] at h
    exact Nat.le_of_lt_succ h
  have filt (x) : N x=T.filter (G.Adj x) := by ext; simp [N,mask,and_comm]
  have exchange : (∑ x∈T, ∑ y∈N x, d y)=∑ y∈T, d y*d y := by
    simp only [filt,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [G.adj_comm _ y]
    rw [← sum_filter,← filt,sum_const,Nat.nsmul_eq_mul]
  have upper (x) (hx : x∈T) : d x*d x+(∑ y∈N x, d y)≤d x*8 := by
    have e := sum_le_sum (fun y hy => edgeBound x hx y hy)
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using e
  have bound := sum_le_sum upper
  rw [sum_add_distrib,exchange,← sum_mul] at bound
  have tangent (k : ℕ) : 8*k≤k*k+16 := by
    zify; nlinarith [sq_nonneg ((k:ℤ)-4)]
  have lower := sum_le_sum (s:=T) (fun z _ => tangent (d z))
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at lower
  apply no_four_regular_nine G ht T nine
  intro z hz
  change d z=4
  by_contra different
  have strict : 8*d z<d z*d z+16 := by
    have ne : (d z:ℤ)-4≠0 := by omega
    zify; nlinarith [sq_pos_of_ne_zero ne]
  have e := sum_lt_sum (s:=T) (fun q _ => tangent (d q)) ⟨z,hz,strict⟩
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at e
  omega

/-- If four vertices have the same nine neighbors in a triangle-free graph
of order 22 with at most 89 edges, deleting at most seventeen edges makes
the graph bipartite. Other vertices may have arbitrary degrees. -/
theorem four_common_nines_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card≤89) (a : V) (da : G.degree a=9)
    (many : 4≤(univ.filter (fun b => G.neighborFinset b=G.neighborFinset a)).card) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let S := G.neighborFinset a
  obtain ⟨C,subC,four⟩ := exists_subset_card_eq many
  let T := Sᶜ\C
  let wt (U : Finset V) := ∑ z∈U, G.degree z
  have budget (U : Finset V) (ind : Independent G U) : wt U+18≤G.edgeFinset.card := by
    have e := independent_identity G U ind
    have no : 34<lossOn G univ (fun x => decide (x∈U)) := by by_contra! h; exact bad ⟨_,h⟩
    change _+2*wt U=2*G.edgeFinset.card at e
    omega
  have tw (b) (hb : b∈C) : G.neighborFinset b=S := (mem_filter.mp (subC hb)).2
  have cs : C ⊆ Sᶜ := fun b hb => mem_compl.mpr fun bs =>
    G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp ((tw b hb).symm ▸ bs))
  have indS : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have wtS := budget S indS
  have tc : T.card=9 := by
    have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
    dsimp only [T]; rw [card_sdiff_of_subset cs,card_compl,order,four,nine]
  have dis : Disjoint T C := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have split : T∪C=Sᶜ := sdiff_union_of_subset cs
  have comp : Sᶜ∪S=univ := (union_comm _ _).trans (Finset.union_compl S)
  have out (z) (hz : z∈C) (x) (hx : x∈Sᶜ) : ¬G.Adj z x := fun e =>
    mem_compl.mp hx (tw z hz ▸ (G.mem_neighborFinset _ _).mpr e)
  have indC : Independent G C := fun z hz x hx => out z hz x (cs hx)
  have degrees (z) (hz : z∈C) : G.degree z=9 := (G.card_neighborFinset_eq_degree z).symm.trans
    ((congrArg card (tw z hz)).trans ((G.card_neighborFinset_eq_degree a).trans da))
  have wtC : wt C=36 := by change (∑ z∈C, G.degree z)=36; rw [sum_congr rfl degrees,sum_const,Nat.nsmul_eq_mul,four]
  have rem := volume_union G T C dis
  have no (z) (hz : z∈C) : (mask G T z).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    out z hz y (mem_sdiff.mp (mem_inter.mp hy).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  rw [split,independent_zero G C indC,sum_eq_zero no] at rem
  have vol := volume_union G Sᶜ S disjoint_compl_left
  have row (s) (hs : s∈S) : (mask G Sᶜ s).card=G.degree s := by
    have sub : G.neighborFinset s⊆Sᶜ := fun y hy => mem_compl.mpr fun ys => indS s hs y ys ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr sub]
  rw [comp,independent_zero G S indS,sum_congr rfl row,rem] at vol
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges] at vol
  change 2*G.edgeFinset.card=((∑ z∈T, (mask G T z).card)+0+2*0)+0+2*wt S at vol
  obtain ⟨x,_,y,_,xy,partition⟩ := dense_nine_split G ht T tc (by omega)
  have gain (v : V) : wt C+wt (mask G T v)+18≤G.edgeFinset.card := by
    have ind : Independent G (C∪mask G T v) := by
      intro z hz q hq eq
      rcases mem_union.mp hz with h|h <;> rcases mem_union.mp hq with k|k
      · exact indC z h q k eq
      · exact out z h q (mem_sdiff.mp (mem_inter.mp k).2).1 eq
      · exact out q k z (mem_sdiff.mp (mem_inter.mp h).2).1 eq.symm
      · exact neighbor_independent G ht v z q (mem_inter.mp h).1 (mem_inter.mp k).1 eq
    have e := budget _ ind
    change (∑ z∈C∪mask G T v, G.degree z)+18≤_ at e
    rwa [sum_union (dis.symm.mono_right (show mask G T v⊆T from inter_subset_right))] at e
  have halves := sum_union (f:=fun z => G.degree z) (mask_disjoint G ht T xy)
  rw [partition] at halves
  change wt T=wt (mask G T x)+wt (mask G T y) at halves
  have rest := sum_union (f:=fun z => G.degree z) dis
  rw [split] at rest
  have total := sum_union (f:=fun z => G.degree z) (show Disjoint Sᶜ S from disjoint_compl_left)
  rw [comp,G.sum_degrees_eq_twice_card_edges,rest] at total
  change 2*G.edgeFinset.card=wt T+wt C+wt S at total
  have ex := gain x; have ey := gain y
  omega

#print axioms four_common_nines_cut

private theorem high_switch_budget_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    ∀ U⊆Sᶜ, Independent G U →
      d+1+(∑ x∈U, G.degree x)≤A.card+2*(∑ x∈U, (mask G S x).card) := by
  classical
  intro A S d U sub ind
  have isS : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have bal := (high_budget_87 G ht order mass cap bad a (mem_filter.mpr ⟨mem_univ _,da⟩)).2
  change d+70=A.card+(∑ z∈S, G.degree z) at bal
  have e := transfer G S U (disjoint_left.mpr fun z hz hu => mem_compl.mp (sub hu) hz) isS ind
  have no : 34<lossOn G univ (fun x => decide (x∈S∪U)) := by by_contra! h; exact bad ⟨_,h⟩
  omega

/-- In an 87-edge obstruction, all high vertices sharing at most four
neighbors with a fixed high vertex have a joint budget. An intersection
of three costs three units and an intersection of four costs one. -/
theorem high_overlap_budget_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x∩S).card
    let B := A.filter fun x => n x≤4
    (∑ x∈Sᶜ, (8-G.degree x))+1+(∑ x∈B, (9-2*n x))≤A.card := by
  classical
  intro A S n B
  have ia := (obstruction_profile G ht order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have sub : B⊆A := filter_subset _ _
  have ind : Independent G B := fun x hx y hy => ia x (sub hx) y (sub hy)
  have out : B⊆Sᶜ := fun x hx => mem_compl.mpr fun h => ia a ha x (sub hx) ((G.mem_neighborFinset _ _).mp h)
  have gain := high_switch_budget_87 G ht order mass cap bad a da B out ind
  change (∑ x∈Sᶜ, (8-G.degree x))+1+(∑ x∈B, G.degree x)≤A.card+2*(∑ x∈B, n x) at gain
  have row (x) (hx : x∈B) : (9-2*n x)+2*n x=G.degree x := by
    have l : n x≤4 := (mem_filter.mp hx).2
    have h : G.degree x=9 := (mem_filter.mp (sub hx)).2; omega
  have tally := sum_congr rfl row
  rw [sum_add_distrib,← mul_sum] at tally
  omega

private theorem high_pair_balance_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let m := (R∩S).card
    let P := S\R
    let Q := R\S
    let W := S∪R
    let e := ∑ x∈Q, (G.neighborFinset x∩P).card
    let D := ∑ x∈Wᶜ, (8-G.degree x)
    0<Q.card ∧ P.card=Q.card ∧ Q.card+m=9 ∧ e≤Q.card*Q.card ∧
      (∑ x∈Sᶜ, (8-G.degree x))+10≤A.card+2*m ∧ 8*Q.card+D+1≤A.card+2*e ∧
      lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*D=34+2*A.card+4*e := by
  classical
  intro A S R m P Q
  let d := ∑ x∈Sᶜ, (8-G.degree x)
  let e := ∑ x∈Q, (mask G P x).card
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree b).trans db
  have t : Q.card+m=9 := (card_sdiff_add_card_inter R S).trans r9
  have p : P.card+m=9 := by
    have h := card_sdiff_add_card_inter S R; rw [inter_comm S R,s9] at h; exact h
  have pos : 0<Q.card := by
    by_contra! empty
    have sub : R⊆S := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : Q.card=0))
    exact diff (eq_of_subset_of_card_le sub (by omega)).symm
  have ia := (obstruction_profile G ht order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have ob : b∈Sᶜ := mem_compl.mpr fun h => ia a ha b hb ((G.mem_neighborFinset _ _).mp h)
  have one := high_switch_budget_87 G ht order mass cap bad a da {b} (singleton_subset_iff.mpr ob)
    (fun x hx y hy => by rw [mem_singleton.mp hx,mem_singleton.mp hy]; exact G.loopless.irrefl _)
  simp only [sum_singleton,db] at one
  change d+1+9≤A.card+2*m at one
  have indR : Independent G R := fun x hx y hy => neighbor_independent G ht b x y hx hy
  have sub : Q⊆Sᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have ind : Independent G Q := fun x hx y hy => indR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have row (x) (hx : x∈Q) : (mask G S x).card=(mask G P x).card := by
    congr 1
    ext y
    constructor
    · intro h
      have ys := (mem_inter.mp h).2
      exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨ys,fun yr =>
        indR x (mem_sdiff.mp hx).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩⟩
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩

  let W := S∪R
  let δ (x : V) := 8-G.degree x
  have cut := transfer G S Q (disjoint_left.mpr fun z hs hq => (mem_sdiff.mp hq).2 hs)
    (fun x hx y hy => neighbor_independent G ht a x y hx hy) ind
  have unionEq : S∪Q=W := by ext; simp only [Q,W,mem_union,mem_sdiff]; tauto
  rw [unionEq,sum_congr rfl row,mass] at cut
  have weight := (high_budget_87 G ht order mass cap bad a ha).2
  change d+70=A.card+(∑ x∈S,G.degree x) at weight
  have low (x) (hx : x∈Q) : G.degree x≤8 := by
    have out : x∉A := fun h => ia b hb x h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1)
    have dbound := cap x
    have dne : G.degree x≠9 := fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩)
    omega
  have vol := sum_congr (s₁:=Q) rfl (fun x hx => Nat.sub_add_cancel (low x hx))
  change (∑ x∈Q, (δ x+G.degree x))=∑ _∈Q, 8 at vol
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at vol
  have comp : Sᶜ\Q=Wᶜ := by ext; simp only [Q,W,mem_sdiff,mem_compl,mem_union]; tauto
  have split := sum_sdiff sub (f:=δ)
  rw [comp] at split
  change (∑ x∈Wᶜ,δ x)+(∑ x∈Q,δ x)=d at split
  change lossOn G univ (fun x => decide (x∈W))+2*((∑ x∈S,G.degree x)+∑ x∈Q,G.degree x)=2*87+4*e at cut
  have no : 34<lossOn G univ (fun x => decide (x∈W)) := by by_contra! h; exact bad ⟨_,h⟩
  have top (x) (_ : x∈Q) : (mask G P x).card≤P.card := card_le_card inter_subset_right
  have ceiling := sum_le_sum top
  rw [sum_const,Nat.nsmul_eq_mul,show P.card=Q.card by omega] at ceiling
  change e≤Q.card*Q.card at ceiling
  refine ⟨pos,by omega,t,ceiling,one,?_,?_⟩
  · change 8*Q.card+(∑ x∈Wᶜ,δ x)+1≤A.card+2*e
    omega
  · change lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*(∑ x∈Wᶜ,δ x)=34+2*A.card+4*e
    omega

/-- For at most six high vertices, distinct high neighborhoods have
overlap at most five. Between their differences of size t there are at
least 4t-2 edges. The outside degree deficit also bounds the overlap
from below. -/
theorem high_pair_cross_edges_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (few : (univ.filter (fun x => G.degree x=9)).card≤6) (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let m := (R∩S).card
    let P := S\R
    let Q := R\S
    m≤5 ∧ (∑ x∈Sᶜ, (8-G.degree x))+10≤A.card+2*m ∧
      4*Q.card≤(∑ x∈Q, (G.neighborFinset x∩P).card)+2 := by
  classical
  intro A S R m P Q
  obtain ⟨pos,_,t,ceiling,one,lower,_⟩ := high_pair_balance_87 G ht order mass cap bad a b da db diff
  let e := ∑ x∈Q, (G.neighborFinset x∩P).card
  change 0<Q.card at pos
  change Q.card+m=9 at t
  change e≤Q.card*Q.card at ceiling
  change 8*Q.card+_+1≤A.card+2*e at lower
  change A.card≤6 at few
  have edgeFloor : 4*Q.card≤e+2 := by omega
  refine ⟨?_,one,edgeFloor⟩
  by_contra! large
  have possibilities : Q.card=1 ∨ Q.card=2 ∨ Q.card=3 := by omega
  rcases possibilities with h|h|h <;> rw [h] at edgeFloor ceiling <;> omega

#print axioms high_overlap_budget_87
#print axioms high_pair_cross_edges_87

/-- With five high vertices, if no two high neighborhoods meet in five
vertices, different high neighborhoods meet in exactly four and at most
two high vertices have a neighborhood occurring only once. -/
theorem five_nines_without_overlap_five (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    (∀ a∈A, ∀ b∈A, (N b∩N a).card≠5) →
      (∀ a∈A, ∀ b∈A, N a≠N b → (N b∩N a).card=4) ∧
      (A.filter fun a => (C a).card=1).card≤2 := by
  classical
  intro A N C noFive
  change A.card=5 at five
  let δ (x : V) := 8-G.degree x
  let d (a : V) := ∑ x∈(N a)ᶜ, δ x
  let B (a : V) := A\C a
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have nine (a) (ha : a∈A) : (N a).card=9 := (G.card_neighborFinset_eq_degree a).trans (deg a ha)
  have sub (a) : C a⊆A := filter_subset _ _
  have self (a) (ha : a∈A) : a∈C a := mem_filter.mpr ⟨ha,rfl⟩
  have cardB (a) : (B a).card+(C a).card=5 := by
    have h := card_le_card (sub a)
    rw [show (B a).card=A.card-(C a).card from card_sdiff_of_subset (sub a)]; omega
  have up (a) (ha : a∈A) (b) (hb : b∈A) (ne : N a≠N b) : (N b∩N a).card≤4 := by
    have u := (high_pair_cross_edges_87 G ht order mass cap bad (by change A.card≤6; omega) a b (deg a ha) (deg b hb) ne).1
    change (N b∩N a).card≤5 at u
    have := noFive a ha b hb; omega
  have sumBound (a) (ha : a∈A) : d a+1+(∑ x∈B a, (9-2*(N x∩N a).card))≤5 := by
    have b : A.filter (fun x => (N x∩N a).card≤4)=B a := by
      ext x
      simp only [B,C,mem_sdiff,mem_filter]
      constructor
      · rintro ⟨hx,le⟩
        refine ⟨hx,fun ⟨_,same⟩ => ?_⟩
        rw [same,inter_self,nine a ha] at le; omega
      · rintro ⟨hx,no⟩
        exact ⟨hx,up a ha x hx (fun eq => no ⟨hx,eq.symm⟩)⟩
    have e := high_overlap_budget_87 G ht order mass cap bad a (deg a ha)
    change d a+1+(∑ x∈A.filter (fun x => (N x∩N a).card≤4), (9-2*(N x∩N a).card))≤A.card at e
    rwa [b,five] at e
  have pos (a) (ha : a∈A) (x) (hx : x∈B a) : 1≤9-2*(N x∩N a).card := by
    obtain ⟨xa,nc⟩ := mem_sdiff.mp hx
    have := up a ha x xa (fun eq => nc (mem_filter.mpr ⟨xa,eq.symm⟩)); omega
  have outside (a) (ha : a∈A) : d a+1≤(C a).card := by
    have e := sum_le_sum (pos a ha)
    rw [sum_const,Nat.nsmul_eq_mul,mul_one] at e
    have s := sumBound a ha; have c := cardB a; omega
  have extreme (a) (ha : a∈A) (b) (hb : b∈A) (ne : N a≠N b) (lo : (N b∩N a).card≤3) :
      1+2*(C b).card≤(C a).card := by
    have bc : C b⊆B a := fun x hx => mem_sdiff.mpr ⟨(sub b hx),fun h =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp hx).2)⟩
    have id : (B a).filter (fun x => x∈C b)=C b := by
      ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨bc h,h⟩⟩
    have costs (x) (hx : x∈B a) : 1+(if x∈C b then 2 else 0)≤9-2*(N x∩N a).card := by
      split
      · rename_i h; rw [(mem_filter.mp h).2]; omega
      · simpa using pos a ha x hx
    have e := sum_le_sum costs
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,sum_ite,mul_zero,add_zero,id] at e
    have s := sumBound a ha; have c := cardB a; omega
  have overlap (a) (ha : a∈A) (b) (hb : b∈A) (ne : N a≠N b) : (N b∩N a).card=4 := by
    have u := up a ha b hb ne
    by_contra other
    have lo : (N b∩N a).card≤3 := by omega
    have l := extreme a ha b hb ne lo
    have r := extreme b hb a ha ne.symm (by rwa [inter_comm])
    omega
  refine ⟨overlap,?_⟩
  have capC (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! tooMany
    have incl : C a⊆univ.filter (fun b => G.neighborFinset b=G.neighborFinset a) :=
      fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card incl)))
  have pt (x a) (ox : x∉N a) : δ x≤d a :=
    single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) (mem_compl.mpr ox)
  have bounded (x) : δ x≤3 := by
    by_cases common : ∀ a∈A, x∈N a
    · have inc : A⊆G.neighborFinset x := fun a ha => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (common a ha)).symm
      have e := card_le_card inc; rw [five,G.card_neighborFinset_eq_degree] at e
      dsimp [δ]; omega
    · push Not at common; obtain ⟨a,ha,no⟩ := common
      have e := outside a ha; have c := capC a ha; have p := pt x a no; omega
  let J := A.filter (fun a => (C a).card=1)
  by_contra! many
  change 2<J.card at many
  obtain ⟨U,uj,szu⟩ := exists_subset_card_eq (show 3≤J.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp szu
  have ja : a∈J := uj (by simp)
  have jb : b∈J := uj (by simp)
  have jc : c∈J := uj (by simp)
  have high (z) (hz : z∈J) : z∈A := (mem_filter.mp hz).1
  have unique (u v) (hu : u∈J) (hv : v∈J) (uv : u≠v) : N u≠N v := by
    intro same
    have one : (C u).card≤1 := ((mem_filter.mp hu).2 : (C u).card=1).le
    exact uv (card_le_one.mp one u (self u (high u hu)) v (mem_filter.mpr ⟨high v hv,same.symm⟩))
  have pair (u v) (hu : u∈J) (hv : v∈J) (ne : u≠v) : (N u∩N v).card=4 :=
    overlap v (high v hv) u (high u hu) (unique v u hv hu ne.symm)
  let F := (N a∩N b)∩N c
  have two : F.card≤2 := by
    have ia := (obstruction_profile G ht order cap bad).1
    have incl (z) (hz : z∈A) : N z⊆Aᶜ := fun w hw => mem_compl.mpr fun wa =>
      ia z hz w wa ((G.mem_neighborFinset _ _).mp hw)
    have sz := card_le_card (union_subset (union_subset (incl a (high a ja)) (incl b (high b jb))) (incl c (high c jc)))
    rw [card_compl,order,five] at sz
    have u := card_union_add_card_inter (N a) (N b)
    have v := card_union_add_card_inter (N a∪N b) (N c)
    have z := card_union_add_card_inter (N a∩N c) (N b∩N c)
    rw [← union_inter_distrib_right] at z
    have same : (N a∩N c)∩(N b∩N c)=F := by ext; simp only [F,mem_inter]; tauto
    rw [same,pair a c ja jc ac,pair b c jb jc bc] at z
    rw [nine a (high a ja),nine b (high b jb),pair a b ja jb ab] at u
    rw [nine c (high c jc)] at v; omega
  have zero (z) (hz : z∈J) (x) (hx : x∉N z) : δ x=0 := by
    have n : (C z).card=1 := (mem_filter.mp hz).2
    have l := outside z (high z hz); have p := pt x z hx; omega
  have none (x) (hx : x∈Fᶜ) : δ x=0 := by
    by_contra ne
    have hit (z) (hz : z∈J) : x∈N z := by by_contra h; exact ne (zero z hz x h)
    exact mem_compl.mp hx (mem_inter.mpr ⟨mem_inter.mpr ⟨hit a ja,hit b jb⟩,hit c jc⟩)
  have all := sum_add_sum_compl A δ
  rw [sum_eq_zero (s:=A) (fun z hz => show δ z=0 by simp [δ,deg z hz]),zero_add] at all
  have total := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at total
  rw [mass,five,all] at total
  have parts := sum_add_sum_compl F δ
  rw [sum_eq_zero none,add_zero] at parts
  have lim := sum_le_sum (s:=F) (fun x _ => bounded x)
  rw [sum_const,Nat.nsmul_eq_mul] at lim
  omega

#print axioms five_nines_without_overlap_five

private theorem missing_rectangle_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (I : Finset V) (ind : Independent G I) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    (I∩(S\R)).card*(I∩(R\S)).card≤((univ.filter (fun x => G.degree x=9)).card-1)/2 := by
  classical
  intro S R
  let P := S\R
  let Q := R\S
  let h := (I∩P).card
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree b).trans db
  change (S∩R).card=5 at five
  have ne : S≠R := by intro e; rw [e,inter_self,r9] at five; omega
  have pc : P.card=4 := by have t := card_sdiff_add_card_inter S R; change P.card+_=S.card at t; omega
  have qc : Q.card=4 := by have t := card_sdiff_add_card_inter R S; rw [inter_comm R S] at t; change Q.card+_=R.card at t; omega
  have lower := (high_pair_balance_87 G ht order mass cap bad a b da db ne).2.2.2.2.2.1
  change 8*Q.card+_+1≤(univ.filter (fun x => G.degree x=9)).card+2*(∑ x∈Q, (mask G P x).card) at lower
  have row (x) (_ : x∈Q) : (mask G P x).card+(if x∈I then h else 0)≤P.card := by
    split
    · rename_i xi
      have dis : Disjoint (mask G P x) (I∩P) := disjoint_left.mpr fun y hy iy =>
        ind x xi y (mem_inter.mp iy).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      have e := card_le_card (show mask G P x ∪ (I∩P) ⊆ P from union_subset inter_subset_right inter_subset_right)
      rwa [card_union_of_disjoint dis] at e
    · simpa using (card_le_card (show mask G P x⊆P from inter_subset_right))
  have e := sum_le_sum row
  have filt : Q.filter (fun x => x∈I)=I∩Q := by ext; simp [and_comm]
  simp only [sum_add_distrib,sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero,filt,pc,qc] at e
  rw [qc] at lower
  change h*(I∩Q).card≤((univ.filter (fun x => G.degree x=9)).card-1)/2
  rw [mul_comm h]; omega

set_option maxHeartbeats 2000000 in
private theorem triple_arithmetic_87 (p q r t i j k : ℕ)
    (hp : 3≤p ∧ p≤5) (hq : 3≤q ∧ q≤5) (hr : 3≤r ∧ r≤5) (ht : t≤5)
    (ts : t≤p ∧ t≤q ∧ t≤r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (xp : p=5 → (q-t)*(r-t)≤2) (xq : q=5 → (p-t)*(r-t)≤2) (xr : r=5 → (p-t)*(q-t)≤2)
    (cost : (p-t)*(4+k-p)+(q-t)*(4+j-q)+(r-t)*(4+i-r)+t*(13+t-(p+q+r))≤7) :
    i=1 ∧ j=1 ∧ k=1 ∧ t=3 ∧
      ((p=4 ∧ q=5 ∧ r=5) ∨ (p=5 ∧ q=4 ∧ r=5) ∨ (p=5 ∧ q=5 ∧ r=4)) := by
  obtain ⟨p0,p1⟩ := hp; obtain ⟨q0,q1⟩ := hq; obtain ⟨r0,r1⟩ := hr
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases t <;>
    norm_num at * <;> omega

/-- Necessary overlap and deficit inequalities for three distinct degree-nine neighborhoods. -/
private structure TripleBudget (h p q r t i j k : ℕ) : Prop where
  hp : 10≤h+2*p ∧ p≤5
  hq : 10≤h+2*q ∧ q≤5
  hr : 10≤h+2*r ∧ r≤5
  small : t≤5
  triple : t≤p ∧ t≤q ∧ t≤r
  hi : 1 ≤ i
  hj : 1 ≤ j
  hk : 1 ≤ k
  cover : 5+h+t≤p+q+r
  xp : p=5 → (q-t)*(r-t)≤(h-1)/2
  xq : q=5 → (p-t)*(r-t)≤(h-1)/2
  xr : r=5 → (p-t)*(q-t)≤(h-1)/2
  cost : (p-t)*(4+k-p)+(q-t)*(4+j-q)+(r-t)*(4+i-r)+t*(13+t-(p+q+r))≤2+h

private theorem bounded_high_triple_budget_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    let t := ((N a∩N b)∩N c).card
    p≤5 → q≤5 → r≤5 → TripleBudget A.card p q r t (C a).card (C b).card (C c).card ∧
      ((N a∪N b)∪N c).card+(p+q+r)=27+t := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r t p5 q5 r5
  let F := (N a∩N b)∩N c
  let D (x y z : V) := (N x∩N y)\N z
  let δ (x : V) := 8-G.degree x
  have deg (z) (hz : z∈A) : G.degree z=9 := (mem_filter.mp hz).2
  have nine (z) (hz : z∈A) : (N z).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg z hz)
  have ia := (obstruction_profile G ht order cap bad).1
  have out (x) (hx : x∈A) (y) (hy : y∈A) : x∉N y := fun h =>
    ia y hy x hx ((G.mem_neighborFinset _ _).mp h)
  have ind (z) : Independent G (N z) := fun x hx y hy => neighbor_independent G ht z x y hx hy
  have pos (z) (hz : z∈A) : 1≤(C z).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have range' (x y) (hx : x∈A) (hy : y∈A) (ne : N x≠N y) :
      10≤A.card+2*(N x∩N y).card := by
    have lo := (high_pair_balance_87 G ht order mass cap bad y x (deg y hy) (deg x hx) ne.symm).2.2.2.2.1
    change _+10≤A.card+2*(N x∩N y).card at lo
    omega
  have hp : 10≤A.card+2*p ∧ p≤5 := ⟨range' a b ha hb ab,p5⟩
  have hq : 10≤A.card+2*q ∧ q≤5 := ⟨range' a c ha hc ac,q5⟩
  have hr : 10≤A.card+2*r ∧ r≤5 := ⟨range' b c hb hc bc,r5⟩
  have tr (x y z : Finset V) : (x∩z)∩y=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have rotate (x y z : Finset V) : (y∩z)∩x=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have sizeD (x y z : V) : (D x y z).card+((N x∩N y)∩N z).card=(N x∩N y).card :=
    card_sdiff_add_card_inter _ _
  have size1 := sizeD a b c; have size2 := sizeD a c b; have size3 := sizeD b c a
  rw [tr] at size2; rw [rotate (N a) (N b) (N c)] at size3
  change (D a b c).card+t=p at size1; change (D a c b).card+t=q at size2; change (D b c a).card+t=r at size3
  have prod (x y z) (hx : x∈A) (hy : y∈A) (m : (N x∩N y).card=5) :
      (D x z y).card*(D y z x).card≤(A.card-1)/2 := by
    have e := missing_rectangle_87 G ht order mass cap bad x y (deg x hx) (deg y hy) m (N z) (ind z)
    change ((N z)∩(N x\N y)).card*((N z)∩(N y\N x)).card≤(A.card-1)/2 at e
    have eq (u v) : N z∩(N u\N v)=D u z v := by ext; simp only [D,mem_inter,mem_sdiff]; tauto
    rwa [eq,eq] at e
  have flipD (x y z) : D x y z=D y x z := by dsimp [D]; rw [inter_comm]
  have prod1 (h : p=5) : (q-t)*(r-t)≤(A.card-1)/2 := by
    have e := prod a b c ha hb h
    rwa [show q-t=(D a c b).card by omega,show r-t=(D b c a).card by omega]
  have prod2 (h : q=5) : (p-t)*(r-t)≤(A.card-1)/2 := by
    have e := prod a c b ha hc h; rw [flipD c b a] at e
    rwa [show p-t=(D a b c).card by omega,show r-t=(D b c a).card by omega]
  have prod3 (h : r=5) : (p-t)*(q-t)≤(A.card-1)/2 := by
    have e := prod b c a hb hc h; rw [flipD b a c,flipD c a b] at e
    rwa [show p-t=(D a b c).card by omega,show q-t=(D a c b).card by omega]
  have costD (x y z) (hx : x∈A) (hy : y∈A) :
      (D x y z).card*(4+(C z).card-(N x∩N y).card)≤∑ v∈D x y z, δ v := by
    have row (v) (hv : v∈D x y z) : 4+(C z).card-(N x∩N y).card≤δ v := by
      have sub : G.neighborFinset v∪C z ⊆ (N x∪N y)ᶜ := by
        intro w hw; apply mem_compl.mpr; intro h
        rcases mem_union.mp hw with adj|cw
        · exact (mem_union.mp h).elim
            (fun a' => ind x v (mem_inter.mp (mem_sdiff.mp hv).1).1 w a' ((G.mem_neighborFinset _ _).mp adj))
            (fun b' => ind y v (mem_inter.mp (mem_sdiff.mp hv).1).2 w b' ((G.mem_neighborFinset _ _).mp adj))
        · exact (mem_union.mp h).elim (out w (mem_filter.mp cw).1 x hx) (out w (mem_filter.mp cw).1 y hy)
      have di : Disjoint (G.neighborFinset v) (C z) := disjoint_left.mpr fun w adj cw =>
        (mem_sdiff.mp hv).2 ((mem_filter.mp cw).2 ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm)
      have count := card_le_card sub
      rw [card_union_of_disjoint di,G.card_neighborFinset_eq_degree,card_compl,order] at count
      have e := card_union_add_card_inter (N x) (N y); rw [nine x hx,nine y hy] at e
      have sz := card_le_univ (N x∪N y); rw [order] at sz
      dsimp [δ]; omega
    have e := sum_le_sum row; rwa [sum_const,Nat.nsmul_eq_mul] at e
  let W := (N a∪N b)∪N c
  have cardW : W.card+(p+q+r)=27+t := by
    have u := card_union_add_card_inter (N a) (N b)
    have v := card_union_add_card_inter (N a∪N b) (N c)
    have w := card_union_add_card_inter (N a∩N c) (N b∩N c)
    rw [← union_inter_distrib_right] at w
    have eq : (N a∩N c)∩(N b∩N c)=F := by ext; simp only [F,mem_inter]; tauto
    rw [eq] at w
    rw [nine a ha,nine b hb] at u; rw [nine c hc] at v
    change _+p=9+9 at u; change W.card+_= _+9 at v; change _+t=q+r at w; omega
  have costF : t*(13+t-(p+q+r))≤∑ x∈F, δ x := by
    have row (v) (hv : v∈F) : 13+t-(p+q+r)≤δ v := by
      have sub : G.neighborFinset v⊆Wᶜ := by
        intro w hw; apply mem_compl.mpr; intro h
        have adj := (G.mem_neighborFinset _ _).mp hw
        exact (mem_union.mp h).elim (fun ab' => (mem_union.mp ab').elim
          (fun hs => ind a v (mem_inter.mp (mem_inter.mp hv).1).1 w hs adj)
          (fun hs => ind b v (mem_inter.mp (mem_inter.mp hv).1).2 w hs adj))
          (fun hs => ind c v (mem_inter.mp hv).2 w hs adj)
      have e := card_le_card sub
      rw [G.card_neighborFinset_eq_degree,card_compl,order] at e
      have sz := card_le_univ W; rw [order] at sz; dsimp [δ]; omega
    have e := sum_le_sum row; rwa [sum_const,Nat.nsmul_eq_mul] at e
  have d12 : Disjoint (D a b c) (D a c b) := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp k).1).2
  have d3 : Disjoint (D a b c∪D a c b) (D b c a) := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_union.mp h).elim
      (fun u => (mem_sdiff.mp k).2 (mem_inter.mp (mem_sdiff.mp u).1).1) (fun u => (mem_sdiff.mp k).2 (mem_inter.mp (mem_sdiff.mp u).1).1)
  have d4 : Disjoint ((D a b c∪D a c b)∪D b c a) F := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_union.mp h).elim (fun u => (mem_union.mp u).elim
      (fun v => (mem_sdiff.mp v).2 (mem_inter.mp k).2) (fun v => (mem_sdiff.mp v).2 (mem_inter.mp (mem_inter.mp k).1).2))
      (fun v => (mem_sdiff.mp v).2 (mem_inter.mp (mem_inter.mp k).1).1)
  have sum := sum_le_univ_sum_of_nonneg (s:=((D a b c∪D a c b)∪D b c a)∪F) (f:=δ) (fun _ => Nat.zero_le _)
  rw [sum_union d4,sum_union d3,sum_union d12] at sum
  have split := sum_add_sum_compl A δ
  rw [sum_eq_zero (s:=A) (fun z hz => show δ z=0 by simp [δ,deg z hz]),zero_add] at split
  have total := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at total
  rw [mass,split] at total
  have e1 := costD a b c ha hb; have e2 := costD a c b ha hc; have e3 := costD b c a hb hc
  change (D a b c).card*(4+(C c).card-p)≤_ at e1
  change (D a c b).card*(4+(C b).card-q)≤_ at e2
  change (D b c a).card*(4+(C a).card-r)≤_ at e3
  have sub : W⊆Aᶜ := by
    intro x hx; apply mem_compl.mpr; intro h
    exact (mem_union.mp hx).elim (fun ab' => (mem_union.mp ab').elim (out x h a ha) (out x h b hb)) (out x h c hc)
  have count := card_le_card sub
  rw [card_compl, order] at count
  refine ⟨⟨hp,hq,hr,by omega,by omega,pos a ha,pos b hb,pos c hc,?_,prod1,prod2,prod3,?_⟩,cardW⟩
  · have bound := card_le_univ A
    rw [order] at bound; omega
  · rw [show p-t=(D a b c).card by omega,show q-t=(D a c b).card by omega,show r-t=(D b c a).card by omega]
    omega

private theorem high_triple_budget_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (few : (univ.filter (fun x => G.degree x=9)).card≤6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    let t := ((N a∩N b)∩N c).card
    TripleBudget A.card p q r t (C a).card (C b).card (C c).card ∧
      ((N a∪N b)∪N c).card+(p+q+r)=27+t := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r t
  have bound (x y) (hx : x∈A) (hy : y∈A) (ne : N x≠N y) : (N x∩N y).card≤5 :=
    (high_pair_cross_edges_87 G ht order mass cap bad few y x (mem_filter.mp hy).2 (mem_filter.mp hx).2 ne.symm).1
  exact bounded_high_triple_budget_87 G ht order mass cap bad a ha b hb c hc ab ac bc
    (bound a b ha hb ab) (bound a c ha hc ac) (bound b c hb hc bc)


set_option maxHeartbeats 600000 in
/-- Any three different neighborhoods of high vertices in a five-high
obstruction must have pairwise overlaps 4,5,5 and triple overlap 3.
Each of these neighborhoods must occur only once. -/
theorem five_high_triple_shape_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    (C a).card=1 ∧ (C b).card=1 ∧ (C c).card=1 ∧ ((N a∩N b)∩N c).card=3 ∧
      ((p=4 ∧ q=5 ∧ r=5) ∨ (p=5 ∧ q=4 ∧ r=5) ∨ (p=5 ∧ q=5 ∧ r=4)) := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r
  obtain ⟨B,_⟩ := high_triple_budget_87 G ht order mass cap (by omega) bad a ha b hb c hc ab ac bc
  rw [five] at B
  obtain ⟨hp,hq,hr,ht',ts,hi,hj,hk,_,xp,xq,xr,cost⟩ := B
  change 10≤5+2*p ∧ p≤5 at hp
  change 10≤5+2*q ∧ q≤5 at hq
  change 10≤5+2*r ∧ r≤5 at hr
  exact triple_arithmetic_87 p q r _ _ _ _ (by omega) (by omega) (by omega) ht' ts hi hj hk xp xq xr cost

#print axioms five_high_triple_shape_87

/-- A five-high obstruction at 87 edges has exactly two high
neighborhoods. One occurs three times, the other twice, and their
intersection has size four or five. -/
theorem five_nines_two_classes_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∃ a∈A, ∃ b∈A, N a≠N b ∧ (C a).card=3 ∧ (C b).card=2 ∧
      (∀ x∈A, N x=N a ∨ N x=N b) ∧ ((N a∩N b).card=4 ∨ (N a∩N b).card=5) := by
  classical
  intro A N C
  change A.card=5 at five
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have self (a) (ha : a∈A) : a∈C a := mem_filter.mpr ⟨ha,rfl⟩
  have capC (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! big
    have sub : C a ⊆ univ.filter (fun b => G.neighborFinset b=G.neighborFinset a) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card sub)))
  have other (a) (ha : a∈A) : ∃ b∈A, N a≠N b := by
    by_contra! same
    have eq : C a=A := filter_true_of_mem fun x hx => (same x hx).symm
    have u := capC a ha; rw [eq] at u; omega
  let m (a b : V) := (N a∩N b).card
  have shape := five_high_triple_shape_87 G ht order mass cap five bad
  have two : ∃ a∈A, ∃ b∈A, N a≠N b ∧ ∀ x∈A, N x=N a ∨ N x=N b := by
    by_contra! more
    have third (a b) (ha : a∈A) (hb : b∈A) (ab : N a≠N b) : ∃ c∈A, N a≠N c ∧ N b≠N c := by
      obtain ⟨c,hc,ca,cb⟩ := more a ha b hb ab
      exact ⟨c,hc,ca.symm,cb.symm⟩
    have unique (a) (ha : a∈A) : (C a).card=1 := by
      obtain ⟨b,hb,ab⟩ := other a ha
      obtain ⟨c,hc,ac,bc⟩ := third a b ha hb ab
      exact (shape a ha b hb c hc ab ac bc).1
    have different (a b) (ha : a∈A) (hb : b∈A) (ab : a≠b) : N a≠N b := by
      intro same
      exact ab (card_le_one.mp (unique a ha).le a (self a ha) b (mem_filter.mpr ⟨hb,same.symm⟩))
    have triple (a b c) (ha : a∈A) (hb : b∈A) (hc : c∈A) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
        (m a b=4 ∧ m a c=5 ∧ m b c=5) ∨ (m a b=5 ∧ m a c=4 ∧ m b c=5) ∨
        (m a b=5 ∧ m a c=5 ∧ m b c=4) :=
      (shape a ha b hb c hc (different a b ha hb ab) (different a c ha hc ac) (different b c hb hc bc)).2.2.2.2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
    let U := A.erase a
    let L := U.filter fun b => m a b≠5
    have neq (z) (hz : z∈U) : a≠z := (mem_erase.mp hz).1.symm
    have high (z) (hz : z∈U) : z∈A := (mem_erase.mp hz).2
    have l1 : L.card≤1 := by
      apply card_le_one.mpr; intro b hb c hc; by_contra bc
      obtain ⟨bu,nb⟩ := mem_filter.mp hb; obtain ⟨cu,nc⟩ := mem_filter.mp hc
      have t := triple a b c ha (high b bu) (high c cu) (neq b bu) (neq c cu) bc
      rcases t with h|h|h
      · exact nc h.2.1
      · exact nb h.1
      · exact nb h.1
    let H := U\L
    have h3 : 3≤H.card := by
      have u : U.card=4 := by rw [show U.card=A.card-1 from card_erase_of_mem ha,five]
      have sub : L⊆U := filter_subset _ _
      change 3≤(U\L).card; rw [card_sdiff_of_subset sub,u]; omega
    have hu (z) (hz : z∈H) : z∈U := (mem_sdiff.mp hz).1
    have fiveRow (z) (hz : z∈H) : m a z=5 := by
      by_contra no; exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hu z hz,no⟩)
    have fourRow (v z) (hv : v∈H) (hz : z∈H) (vz : v≠z) : m v z=4 := by
      have t := triple a v z ha (high v (hu v hv)) (high z (hu z hz)) (neq v (hu v hv)) (neq z (hu z hz)) vz
      have := fiveRow v hv; have := fiveRow z hz; omega
    obtain ⟨Z,zh,z3⟩ := exists_subset_card_eq h3
    obtain ⟨b,c,v,bc,bv,cv,rfl⟩ := card_eq_three.mp z3
    have bh : b∈H := zh (by simp); have ch : c∈H := zh (by simp); have vh : v∈H := zh (by simp)
    have z := triple b c v (high b (hu b bh)) (high c (hu c ch)) (high v (hu v vh)) bc bv cv
    have := fourRow b c bh ch bc; have := fourRow b v bh vh bv; have := fourRow c v ch vh cv; omega
  obtain ⟨a,ha,b,hb,ne,cover⟩ := two
  have di : Disjoint (C a) (C b) := disjoint_left.mpr fun x xa xb => ne ((mem_filter.mp xa).2.symm.trans (mem_filter.mp xb).2)
  have unionEq : C a∪C b=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have cardSum := card_union_of_disjoint di
  rw [unionEq,five] at cardSum
  have ca := capC a ha; have cb := capC b hb
  have few : (univ.filter (fun x => G.degree x=9)).card≤6 := by change A.card≤6; omega
  have upper := (high_pair_cross_edges_87 G ht order mass cap bad few b a (deg b hb) (deg a ha) ne.symm).1
  change m a b≤5 at upper
  have lower : 4≤m a b := by
    by_contra! small
    have ia := (obstruction_profile G ht order cap bad).1
    have gain := high_switch_budget_87 G ht order mass cap bad a (deg a ha) (C b)
      (fun x hx => mem_compl.mpr fun h => ia a ha x (mem_filter.mp hx).1 ((G.mem_neighborFinset _ _).mp h))
      (fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have dr (x) (hx : x∈C b) : G.degree x=9 := deg x (mem_filter.mp hx).1
    have n (x) (hx : x∈C b) : (mask G (N a) x).card=m a b := by
      change (N x∩N a).card=(N a∩N b).card; rw [(mem_filter.mp hx).2,inter_comm]
    change _+1+(∑ x∈C b, G.degree x)≤A.card+2*(∑ x∈C b, (mask G (N a) x).card) at gain
    rw [sum_congr rfl dr,sum_congr rfl n,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,five] at gain
    have l := Nat.mul_le_mul_left (C b).card (show m a b≤3 by omega)
    omega
  have range' : m a b=4 ∨ m a b=5 := by omega
  by_cases size : (C a).card=3
  · exact ⟨a,ha,b,hb,ne,size,by omega,cover,range'⟩
  · refine ⟨b,hb,a,ha,ne.symm,by omega,by omega,fun x hx => (cover x hx).symm,?_⟩
    rw [inter_comm]; exact range'

#print axioms five_nines_two_classes_87

/-- At 87 edges, three different neighborhoods among the five vertices
of maximum degree nine force a cut losing at most seventeen edges. -/
theorem five_nines_three_types_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (types : 3≤((univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  obtain ⟨a,_,b,_,ne,_,_,cover,_⟩ := five_nines_two_classes_87 G ht order mass cap five bad
  have sub : A.image N ⊆ {N a,N b} := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    simpa only [mem_insert,mem_singleton] using cover x hx
  have e := card_le_card sub
  rw [card_pair ne] at e
  change 3≤(A.image N).card at types; omega

#print axioms five_nines_three_types_cut_87

/-- The two high twin classes, their neighborhoods and the remaining vertices.
The first twin class has size three. The second has size two in the five-high case and three in the six-high case. -/
structure FiveHighParts (V : Type*) where
  S : Finset V
  R : Finset V
  C : Finset V
  D : Finset V

namespace FiveHighParts

variable (B : FiveHighParts V)

noncomputable def F := B.S∩B.R
noncomputable def P := B.S\B.R
noncomputable def Q := B.R\B.S
noncomputable def W := B.S∪B.R
noncomputable def A := B.C∪B.D
noncomputable def K := (B.W∪B.A)ᶜ

/-- Facts certifying that the four sets come from the high vertices of G. -/
structure Valid (second : ℕ := 2) : Prop where
  independentS : ∀ x∈B.S, ∀ y∈B.S, ¬G.Adj x y
  independentR : ∀ x∈B.R, ∀ y∈B.R, ¬G.Adj x y
  separate : Disjoint B.W B.A
  different : Disjoint B.C B.D
  twinsC : ∀ x∈B.C, G.neighborFinset x=B.S
  twinsD : ∀ x∈B.D, G.neighborFinset x=B.R
  sizeC : B.C.card=3
  sizeD : B.D.card=second
  sizeS : B.S.card=9
  sizeR : B.R.card=9
  overlap : B.F.card=4 ∨ B.F.card=5
  high : B.A=univ.filter (fun x => G.degree x=9)

omit [Fintype V] in
private theorem fp : Disjoint B.F B.P := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
omit [Fintype V] in
private theorem fq : Disjoint B.F B.Q := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).1
omit [Fintype V] in
private theorem sq : Disjoint B.S B.Q := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
omit [Fintype V] in
private theorem splitS : B.F∪B.P=B.S := by ext; simp only [F,P,mem_union,mem_sdiff,mem_inter]; tauto
omit [Fintype V] in
private theorem splitR : B.F∪B.Q=B.R := by ext; simp only [F,Q,mem_union,mem_sdiff,mem_inter]; tauto
omit [Fintype V] in
private theorem splitW : B.S∪B.Q=B.W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto

private theorem rows (x : V) : (mask G B.W x).card=(mask G B.F x).card+(mask G B.P x).card+(mask G B.Q x).card := by
  have s := mask_add G x B.F B.P B.fp; rw [B.splitS] at s
  have w := mask_add G x B.S B.Q B.sq; rwa [B.splitW,s] at w

private theorem high_neighbors {second : ℕ} (v : B.Valid G second) (x) (hx : x∈B.A) : G.neighborFinset x⊆B.W := by
  rcases mem_union.mp hx with h|h
  · rw [v.twinsC x h]; exact subset_union_left
  · rw [v.twinsD x h]; exact subset_union_right

private theorem noHigh {second : ℕ} (v : B.Valid G second) (x) (hx : x∈B.A) (y) (hy : y∉B.W) : ¬G.Adj x y :=
  fun adj => hy (B.high_neighbors G v x hx ((G.mem_neighborFinset _ _).mpr adj))

private theorem independentA {second : ℕ} (v : B.Valid G second) : Independent G B.A := fun x hx y hy =>
  B.noHigh G v x hx y (Finset.disjoint_right.mp v.separate hy)

/-- Ordered cost of a coloring that is constant on each of the five large
sets. The coloring on K is arbitrary. The P color is fixed to false. -/
noncomputable def score (f q u v : Bool) (k : V → Bool) (second : ℕ := 2) : ℕ :=
  let same (b d : Bool) : ℕ := if b=d then 1 else 0
  let e := ∑ z∈B.Q, (G.neighborFinset z∩B.P).card
  lossOn G B.K k+2*(same q false*e+
    3*(same u f*B.F.card+same u false*B.P.card)+
    second*(same v f*B.F.card+same v q*B.Q.card)+
    ∑ z∈B.K, (same (k z) f*(G.neighborFinset z∩B.F).card+
      same (k z) false*(G.neighborFinset z∩B.P).card+same (k z) q*(G.neighborFinset z∩B.Q).card))

private theorem constant_row (color : V → Bool) (T : Finset V) (b : Bool)
    (constant : ∀ y∈T, color y=b) (x : V) :
    (∑ y∈T, mono G color x y)=(if color x=b then 1 else 0)*(mask G T x).card := by
  classical
  by_cases eq : color x=b
  · have row (y) (hy : y∈T) : mono G color x y=if G.Adj x y then 1 else 0 := by simp [mono,constant y hy,eq]
    have filt : T.filter (G.Adj x)=mask G T x := by ext; simp [mask,and_comm]
    rw [sum_congr rfl row]; simp [eq,filt]
  · have zero (y) (hy : y∈T) : mono G color x y=0 := by simp [mono,constant y hy,eq]
    rw [sum_eq_zero zero]; simp [eq]

omit [Fintype V] in
private theorem independent_loss (I : Finset V) (ind : Independent G I) (color : V → Bool) :
    lossOn G I color=0 :=
  sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [mono,ind x hx y hy]

/-- Every numerical score is attained by an actual coloring of the graph. -/
theorem realize {second : ℕ} (ok : B.Valid G second) (f q u v : Bool) (k : V → Bool) :
    ∃ color : V → Bool, lossOn G univ color=B.score G f q u v k second := by
  classical
  let same (b d : Bool) : ℕ := if b=d then 1 else 0
  let color (x : V) := if x∈B.S then (if x∈B.R then f else false)
    else if x∈B.R then q else if x∈B.C then u else if x∈B.D then v else k x
  have cf (x) (hx : x∈B.F) : color x=f := by simp [color,(mem_inter.mp hx).1,(mem_inter.mp hx).2]
  have cp (x) (hx : x∈B.P) : color x=false := by simp [color,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2]
  have cq (x) (hx : x∈B.Q) : color x=q := by simp [color,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2]
  have highOut (x) (hx : x∈B.A) : x∉B.S ∧ x∉B.R := by
    have h := Finset.disjoint_right.mp ok.separate hx
    exact ⟨fun s => h (mem_union_left _ s),fun r => h (mem_union_right _ r)⟩
  have cc (x) (hx : x∈B.C) : color x=u := by
    have h := highOut x (mem_union_left _ hx); simp [color,h.1,h.2,hx]
  have cd (x) (hx : x∈B.D) : color x=v := by
    have h := highOut x (mem_union_right _ hx); simp [color,h.1,h.2,Finset.disjoint_right.mp ok.different hx,hx]
  have ck (x) (hx : x∈B.K) : color x=k x := by
    have h := mem_compl.mp hx
    have aw : x∉B.W := fun w => h (mem_union_left _ w)
    have aa : x∉B.A := fun a => h (mem_union_right _ a)
    simp [color,show x∉B.S from fun s => aw (mem_union_left _ s),show x∉B.R from fun r => aw (mem_union_right _ r),
      show x∉B.C from fun c => aa (mem_union_left _ c),show x∉B.D from fun d => aa (mem_union_right _ d)]
  let row (z : V) (T : Finset V) := ∑ x∈T, mono G color z x
  have rowW (z) : row z B.W=same (color z) f*(mask G B.F z).card+
      same (color z) false*(mask G B.P z).card+same (color z) q*(mask G B.Q z).card := by
    dsimp only [row]; rw [← B.splitW,sum_union B.sq,← B.splitS,sum_union B.fp]
    rw [constant_row G color _ _ cf,constant_row G color _ _ cp,constant_row G color _ _ cq]
  have empty (z : V) (T : Finset V) (no : ∀ y∈T, ¬G.Adj z y) : (mask G T z).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => no y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have srow (z) (hz : z∈B.Q) : row z B.S=same q false*(mask G B.P z).card := by
    dsimp only [row]; rw [← B.splitS,sum_union B.fp,constant_row G color _ _ cf,constant_row G color _ _ cp,cq z hz]
    rw [empty z B.F (fun y hy => ok.independentR z (mem_sdiff.mp hz).1 y (mem_inter.mp hy).2)]
    simp [same]
  have wr := loss_on_union G B.S B.Q B.sq color
  rw [B.splitW,independent_loss G B.S ok.independentS color,independent_loss G B.Q
    (fun x hx y hy => ok.independentR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1) color] at wr
  change lossOn G B.W color=0+0+2*(∑ z∈B.Q, row z B.S) at wr
  rw [sum_congr rfl srow,← mul_sum] at wr
  have cr (z) (hz : z∈B.C) : row z B.W=same u f*B.F.card+same u false*B.P.card := by
    rw [rowW,cc z hz]; simp only [mask,ok.twinsC z hz]
    rw [inter_eq_right.mpr (show B.F⊆B.S from inter_subset_left),inter_eq_right.mpr (show B.P⊆B.S from sdiff_subset),
      disjoint_iff_inter_eq_empty.mp B.sq]; simp
  have dr (z) (hz : z∈B.D) : row z B.W=same v f*B.F.card+same v q*B.Q.card := by
    rw [rowW,cd z hz]; simp only [mask,ok.twinsD z hz]
    have dis : Disjoint B.R B.P := Finset.disjoint_left.mpr fun _ h hp => (mem_sdiff.mp hp).2 h
    rw [inter_eq_right.mpr (show B.F⊆B.R from inter_subset_right),inter_eq_right.mpr (show B.Q⊆B.R from sdiff_subset),
      disjoint_iff_inter_eq_empty.mp dis]; simp
  have mid := loss_on_union G B.W B.A ok.separate color
  rw [independent_loss G B.A (B.independentA G ok) color,wr] at mid
  change _=_+0+2*(∑ z∈B.C∪B.D, row z B.W) at mid
  rw [sum_union ok.different,sum_congr rfl cr,sum_congr rfl dr,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,ok.sizeC,ok.sizeD] at mid
  have kr (z) (hz : z∈B.K) : row z (B.W∪B.A)=same (k z) f*(mask G B.F z).card+
      same (k z) false*(mask G B.P z).card+same (k z) q*(mask G B.Q z).card := by
    have out : z∉B.W := fun h => mem_compl.mp hz (mem_union_left _ h)
    have zero : row z B.A=0 := sum_eq_zero fun x hx => by
      have no : ¬G.Adj z x := fun e => B.noHigh G ok x hx z out e.symm
      simp [mono,no]
    change (∑ x∈B.W∪B.A, mono G color z x)=_
    rw [sum_union ok.separate]; change row z B.W+row z B.A=_
    rw [zero,add_zero,rowW,ck z hz]
  have kres : lossOn G B.K color=lossOn G B.K k := sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [mono,ck x hx,ck y hy]
  have final := loss_on_union G (B.W∪B.A) B.K disjoint_compl_right color
  rw [show (B.W∪B.A)∪B.K=univ from union_compl _,kres,mid] at final
  change _=_+_+2*(∑ z∈B.K, row z (B.W∪B.A)) at final
  rw [sum_congr rfl kr] at final
  refine ⟨color,?_⟩
  unfold score; change lossOn G univ color=lossOn G B.K k+2*(same q false*(∑ z∈B.Q, (mask G B.P z).card)+
    3*(same u f*B.F.card+same u false*B.P.card)+second*(same v f*B.F.card+same v q*B.Q.card)+
    ∑ z∈B.K, (same (k z) f*(mask G B.F z).card+same (k z) false*(mask G B.P z).card+same (k z) q*(mask G B.Q z).card))
  omega

end FiveHighParts

private theorem five_parts_of_obstruction (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ B : FiveHighParts V, B.Valid G := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let C (a : V) := A.filter fun b => N b=N a
  obtain ⟨a,ha,b,hb,ne,three,two,cover,overlap⟩ := five_nines_two_classes_87 G ht order mass cap five bad
  let B : FiveHighParts V := ⟨N a,N b,C a,C b⟩
  have eq : B.A=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have ia := (obstruction_profile G ht order cap bad).1
  refine ⟨B,⟨(fun x hx y hy => neighbor_independent G ht a x y hx hy),
    (fun x hx y hy => neighbor_independent G ht b x y hx hy),?_,?_,(fun x hx => (mem_filter.mp hx).2),
    (fun x hx => (mem_filter.mp hx).2),three,two,?_,?_,overlap,eq⟩⟩
  · rw [eq]; exact Finset.disjoint_left.mpr fun x h hx => (mem_union.mp h).elim
      (fun s => ia a ha x hx ((G.mem_neighborFinset _ _).mp s)) (fun r => ia b hb x hx ((G.mem_neighborFinset _ _).mp r))
  · exact Finset.disjoint_left.mpr fun x hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · exact (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
  · exact (G.card_neighborFinset_eq_degree b).trans (mem_filter.mp hb).2

namespace FiveHighParts
variable (B : FiveHighParts V)

/-- Counts of attachments from a vertex into a specified block. -/
noncomputable def attachments (T : Finset V) (x : V) := (G.neighborFinset x∩T).card
noncomputable def crossEdges := ∑ z∈B.Q, attachments G B.P z
noncomputable def deficit (T : Finset V) := ∑ z∈T, (8-G.degree z)

/-- Necessary arithmetic conditions on the profile of an 87-edge obstruction. -/
structure Admissible (second : ℕ := 2) : Prop where
  side : B.P.card+B.F.card=9
  otherSide : B.Q.card=B.P.card
  remainder : B.K.card+(second-1)=B.F.card
  totalDeficit : deficit G B.F+deficit G B.P+deficit G B.Q+deficit G B.K=5+second
  commonDegree : deficit G B.F+(∑ z∈B.K, attachments G B.F z)=(5-second)*B.F.card
  leftDegree : deficit G B.P+B.crossEdges G+(∑ z∈B.K, attachments G B.P z)=5*B.P.card
  rightDegree : deficit G B.Q+B.crossEdges G+(∑ z∈B.K, attachments G B.Q z)=(8-second)*B.Q.card
  localDegree : ∀ z∈B.K, 8-G.degree z+attachments G B.F z+attachments G B.P z+attachments G B.Q z+attachments G B.K z=8
  edgeBalance : 2*B.crossEdges G+16*B.F.card=(104-2*second)+(∑ z∈B.K, attachments G B.K z)+2*deficit G B.K
  leftBudget : deficit G B.P+deficit G B.K+3*(9-2*B.F.card)≤2+second
  rightBudget : deficit G B.Q+deficit G B.K+second*(9-2*B.F.card)≤2+second
  dense : 4*B.P.card≤B.crossEdges G+2
  missing : ∀ x, B.crossEdges G+attachments G B.P x*attachments G B.Q x≤B.P.card*B.Q.card
  alongEdge : ∀ x y, G.Adj x y →
    attachments G B.F x+attachments G B.F y≤B.F.card ∧
    attachments G B.P x+attachments G B.P y≤B.P.card ∧
    attachments G B.Q x+attachments G B.Q y≤B.Q.card ∧
    B.crossEdges G+attachments G B.P x*attachments G B.Q x+attachments G B.P y*attachments G B.Q y≤B.P.card*B.Q.card

private theorem missing_cross (ht : G.CliqueFree 3) (x : V) :
    B.crossEdges G+attachments G B.P x*attachments G B.Q x≤B.P.card*B.Q.card ∧
    ∀ y, G.Adj x y → B.crossEdges G+attachments G B.P x*attachments G B.Q x+
      attachments G B.P y*attachments G B.Q y≤B.P.card*B.Q.card := by
  classical
  let p (z : V) := attachments G B.P z
  let q (z : V) := attachments G B.Q z
  let blocked (z w : V) := if G.Adj z w then p z else 0
  have row (z w) : p w+blocked z w≤B.P.card := by
    by_cases adj : G.Adj z w
    · have bound := card_le_card (show mask G B.P w ∪ mask G B.P z⊆B.P from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G ht B.P adj.symm)] at bound
      simpa only [blocked,if_pos adj,p,attachments,mask] using bound
    · simpa only [blocked,if_neg adj,add_zero,p,attachments,mask] using (card_le_card (show mask G B.P w⊆B.P from inter_subset_right))
  have count (z : V) : (∑ w∈B.Q, blocked z w)=p z*q z := by
    have filt : B.Q.filter (G.Adj z)=mask G B.Q z := by ext; simp [mask,and_comm]
    simp only [blocked,sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero,filt]
    exact Nat.mul_comm _ _
  constructor
  · have w := sum_le_sum (s:=B.Q) (fun z _ => row x z)
    rw [sum_add_distrib,count,sum_const,Nat.nsmul_eq_mul,mul_comm B.Q.card] at w
    exact w
  · intro y xy
    have both (z : V) : p z+blocked x z+blocked y z≤B.P.card := by
      by_cases hit : G.Adj x z
      · have no : ¬G.Adj y z := neighbor_independent G ht x y z ((G.mem_neighborFinset _ _).mpr xy) ((G.mem_neighborFinset _ _).mpr hit)
        simpa only [blocked,if_neg no,add_zero] using row x z
      · simpa only [blocked,if_neg hit,add_zero] using row y z
    have w := sum_le_sum (s:=B.Q) (fun z _ => both z)
    simp only [sum_add_distrib,count,sum_const,Nat.nsmul_eq_mul] at w
    rw [mul_comm B.Q.card] at w; exact w

/-- The degree and rectangle constraints used by the finite cut search
hold for obstructions with two or three vertices in the second twin class. -/
theorem admissibleFor {second : ℕ} (sizes : second=2 ∨ second=3) (ok : B.Valid G second) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) : B.Admissible G second := by
  classical
  let n (T : Finset V) (x : V) := attachments G T x
  let δ (x : V) := 8-G.degree x
  let D := deficit G
  let e := B.crossEdges G
  let m := B.F.card
  have sep := ok.separate
  have whole : (B.W∪B.A)∪B.K=univ := union_compl _
  have sepK : Disjoint (B.W∪B.A) B.K := disjoint_compl_right
  have asize := card_union_of_disjoint ok.different
  rw [ok.sizeC,ok.sizeD] at asize; change B.A.card=3+second at asize
  have pc := congrArg card B.splitS; rw [card_union_of_disjoint B.fp,ok.sizeS] at pc
  have qc := congrArg card B.splitR; rw [card_union_of_disjoint B.fq,ok.sizeR] at qc
  change m+B.P.card=9 at pc; change m+B.Q.card=9 at qc
  have kc : B.K.card+(second-1)=m := by
    have w := card_union_add_card_inter B.S B.R; rw [ok.sizeS,ok.sizeR] at w; change B.W.card+m=18 at w
    have sz := card_le_univ (B.W∪B.A); rw [order,card_union_of_disjoint sep] at sz
    dsimp only [K]; rw [card_compl,order,card_union_of_disjoint sep]; omega
  have ca (x) : n B.C x=(if x∈B.S then B.C.card else 0) := by
    have eq : mask G B.C x=(if x∈B.S then B.C else ∅) := by
      ext y; by_cases xs : x∈B.S
      · simp only [if_pos xs,mask,mem_inter]; refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
        apply (G.mem_neighborFinset _ _).mpr; apply SimpleGraph.Adj.symm; apply (G.mem_neighborFinset _ _).mp
        rwa [ok.twinsC y hy]
      · simp only [if_neg xs,mask,mem_inter,notMem_empty,iff_false]; rintro ⟨adj,hy⟩
        have h := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
        exact xs (ok.twinsC y hy ▸ h)
    change (mask G B.C x).card=_
    by_cases xs : x∈B.S <;> simp [eq,xs]
  have cb (x) : n B.D x=(if x∈B.R then B.D.card else 0) := by
    have eq : mask G B.D x=(if x∈B.R then B.D else ∅) := by
      ext y; by_cases xr : x∈B.R
      · simp only [if_pos xr,mask,mem_inter]; refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
        apply (G.mem_neighborFinset _ _).mpr; apply SimpleGraph.Adj.symm; apply (G.mem_neighborFinset _ _).mp
        rwa [ok.twinsD y hy]
      · simp only [if_neg xr,mask,mem_inter,notMem_empty,iff_false]; rintro ⟨adj,hy⟩
        have h := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
        exact xr (ok.twinsD y hy ▸ h)
    change (mask G B.D x).card=_
    by_cases xr : x∈B.R <;> simp [eq,xr]
  have splitDeg (x) : G.degree x=n B.F x+n B.P x+n B.Q x+n B.K x+
      (if x∈B.S then 3 else 0)+(if x∈B.R then second else 0) := by
    have all := mask_add G x (B.W∪B.A) B.K sepK
    rw [whole,mask_add G x B.W B.A sep,B.rows,A,mask_add G x B.C B.D ok.different] at all
    change (mask G univ x).card=(n B.F x+n B.P x+n B.Q x)+(n B.C x+n B.D x)+n B.K x at all
    rw [ca,cb,ok.sizeC,ok.sizeD] at all
    rw [show (mask G univ x).card=G.degree x by simp [mask]] at all
    omega
  have zero (T : Finset V) (x : V) (no : ∀ y∈T, ¬G.Adj x y) : n T x=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    no y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have isLow (x) (hx : x∉B.A) : δ x+G.degree x=8 := by
    have ne : G.degree x≠9 := fun d => hx (ok.high.symm ▸ mem_filter.mpr ⟨mem_univ _,d⟩)
    have bound := cap x; dsimp [δ]; omega
  have loW (x) (hx : x∈B.W) : δ x+G.degree x=8 := isLow x (Finset.disjoint_left.mp sep hx)
  have fk (x) (hx : x∈B.F) : δ x+n B.K x=5-second := by
    obtain ⟨xs,xr⟩ := mem_inter.mp hx
    have h := splitDeg x; rw [if_pos xs,if_pos xr] at h
    have f := zero B.F x (fun y hy => ok.independentS x xs y (mem_inter.mp hy).1)
    have p := zero B.P x (fun y hy => ok.independentS x xs y (mem_sdiff.mp hy).1)
    have q := zero B.Q x (fun y hy => ok.independentR x xr y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_left _ xs); omega
  have pk (x) (hx : x∈B.P) : δ x+n B.Q x+n B.K x=5 := by
    obtain ⟨xs,xr⟩ := mem_sdiff.mp hx
    have h := splitDeg x; rw [if_pos xs,if_neg xr] at h
    have f := zero B.F x (fun y hy => ok.independentS x xs y (mem_inter.mp hy).1)
    have p := zero B.P x (fun y hy => ok.independentS x xs y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_left _ xs); omega
  have qk (x) (hx : x∈B.Q) : δ x+n B.P x+n B.K x=8-second := by
    obtain ⟨xr,xs⟩ := mem_sdiff.mp hx
    have h := splitDeg x; rw [if_neg xs,if_pos xr] at h
    have f := zero B.F x (fun y hy => ok.independentR x xr y (mem_inter.mp hy).2)
    have q := zero B.Q x (fun y hy => ok.independentR x xr y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_right _ xr); omega
  have kk (x) (hx : x∈B.K) : δ x+n B.F x+n B.P x+n B.Q x+n B.K x=8 := by
    have out : x∉B.W := fun w => mem_compl.mp hx (mem_union_left _ w)
    have h := splitDeg x
    rw [if_neg (show x∉B.S from fun s => out (mem_union_left _ s)),if_neg (show x∉B.R from fun r => out (mem_union_right _ r))] at h
    have l := isLow x (fun a => mem_compl.mp hx (mem_union_right _ a)); omega
  have switch (T U : Finset V) : (∑ x∈T, n U x)=∑ y∈U, n T y := internal_sum G T U
  have fsum := sum_congr rfl fk; have psum := sum_congr rfl pk; have qsum := sum_congr rfl qk; have ksum := sum_congr rfl kk
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at fsum psum qsum ksum
  rw [switch B.F B.K] at fsum; rw [switch B.P B.Q,switch B.P B.K] at psum; rw [switch B.Q B.K] at qsum
  change D B.F+(∑ x∈B.K, n B.F x)=m*(5-second) at fsum
  change D B.P+e+(∑ x∈B.K, n B.P x)=B.P.card*5 at psum
  change D B.Q+e+(∑ x∈B.K, n B.Q x)=B.Q.card*(8-second) at qsum
  change D B.K+_+_+_+_=B.K.card*8 at ksum
  have wholeDef := deficit_identity G order cap
  dsimp only at wholeDef
  rw [← ok.high,mass,asize] at wholeDef
  have add (U T : Finset V) (d : Disjoint U T) : D (U∪T)=D U+D T := sum_union d
  have allW : D B.W=D B.F+D B.P+D B.Q := by
    rw [← B.splitW,add _ _ B.sq,← B.splitS,add _ _ B.fp]
  have sK : Disjoint B.W B.K := sepK.mono_left subset_union_left
  have compA : B.W∪B.K=B.Aᶜ := by
    ext x; simp only [K,mem_union,mem_compl]; have d : x∈B.W → x∉B.A := fun h => Finset.disjoint_left.mp sep h
    tauto
  change D B.Aᶜ+2*87=176+(3+second) at wholeDef
  rw [← compA,add _ _ sK,allW] at wholeDef
  have total : D B.F+D B.P+D B.Q+D B.K=5+second := by omega
  have dense (a b : V) (ac : a∈B.C) (bd : b∈B.D) : 4*B.Q.card≤e+2 := by
    have aDeg : G.degree a=9 := (G.card_neighborFinset_eq_degree a).symm.trans ((congrArg card (ok.twinsC a ac)).trans ok.sizeS)
    have bDeg : G.degree b=9 := (G.card_neighborFinset_eq_degree b).symm.trans ((congrArg card (ok.twinsD b bd)).trans ok.sizeR)
    have ne : G.neighborFinset a≠G.neighborFinset b := by
      intro eq; rw [ok.twinsC a ac,ok.twinsD b bd] at eq
      have sz : B.F.card=9 := by simp [F,eq,ok.sizeR]
      have o := ok.overlap; omega
    have small : (univ.filter (fun x => G.degree x=9)).card≤6 := by rw [← ok.high,asize]; omega
    have d := (high_pair_cross_edges_87 G ht order mass cap bad small a b aDeg bDeg ne).2.2
    rw [ok.twinsC a ac,ok.twinsD b bd] at d; exact d
  obtain ⟨a,ac⟩ := card_pos.mp (show 0<B.C.card by rw [ok.sizeC]; decide)
  obtain ⟨b,bd⟩ := card_pos.mp (show 0<B.D.card by rw [ok.sizeD]; omega)
  have budget (root : V) (high : G.degree root=9) (U : Finset V) (sub : U⊆(G.neighborFinset root)ᶜ)
      (ia : Independent G U) (degrees : ∀ z∈U, G.degree z=9) (same : ∀ z∈U, (mask G (G.neighborFinset root) z).card=m) :
      D (G.neighborFinset root)ᶜ+1+U.card*9≤3+second+2*(U.card*m) := by
    have h := high_switch_budget_87 G ht order mass cap bad root high U sub ia
    rw [← ok.high,asize,sum_congr rfl degrees,sum_congr rfl same,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h; exact h
  have high (z) (hz : z∈B.A) : G.degree z=9 := by rw [ok.high] at hz; exact (mem_filter.mp hz).2
  have compS : B.Q∪B.K⊆B.Sᶜ := by
    intro z hz; exact mem_compl.mpr ((mem_union.mp hz).elim (fun h => (mem_sdiff.mp h).2)
      (fun h s => mem_compl.mp h (mem_union_left _ (mem_union_left _ s))))
  have compR : B.P∪B.K⊆B.Rᶜ := by
    intro z hz; exact mem_compl.mpr ((mem_union.mp hz).elim (fun h => (mem_sdiff.mp h).2)
      (fun h r => mem_compl.mp h (mem_union_left _ (mem_union_right _ r))))
  have sk (T : Finset V) (s : T⊆B.W) : Disjoint T B.K := sK.mono_left s
  have qp := sum_le_sum_of_subset (f:=δ) compS; rw [sum_union (sk B.Q (fun _ h => mem_union_right _ (mem_sdiff.mp h).1))] at qp
  have pq := sum_le_sum_of_subset (f:=δ) compR; rw [sum_union (sk B.P (fun _ h => mem_union_left _ (mem_sdiff.mp h).1))] at pq
  change D B.Q+D B.K≤D B.Sᶜ at qp; change D B.P+D B.K≤D B.Rᶜ at pq
  have sb := budget a (high a (mem_union_left _ ac)) B.D (fun z hz => mem_compl.mpr fun h =>
    Finset.disjoint_left.mp sep (mem_union_left _ (ok.twinsC a ac ▸ h)) (mem_union_right _ hz))
    (fun z hz y hy => B.independentA G ok z (mem_union_right _ hz) y (mem_union_right _ hy))
    (fun z hz => high z (mem_union_right _ hz)) (fun z hz => by
      dsimp only [mask]; rw [ok.twinsD z hz,ok.twinsC a ac,inter_comm]; rfl)
  have rb := budget b (high b (mem_union_right _ bd)) B.C (fun z hz => mem_compl.mpr fun h =>
    Finset.disjoint_left.mp sep (mem_union_right _ (ok.twinsD b bd ▸ h)) (mem_union_left _ hz))
    (fun z hz y hy => B.independentA G ok z (mem_union_left _ hz) y (mem_union_left _ hy))
    (fun z hz => high z (mem_union_left _ hz)) (fun z hz => by
      dsimp only [mask]; rw [ok.twinsC z hz,ok.twinsD b bd]; rfl)
  rw [ok.twinsC a ac,ok.sizeD] at sb; rw [ok.twinsD b bd,ok.sizeC] at rb
  have budgetBase (z) (hz : z∈B.A) := (high_budget_87 G ht order mass cap bad z (ok.high ▸ hz))
  have ⟨sa,sb'⟩ := budgetBase a (mem_union_left _ ac)
  have ⟨ra,rb'⟩ := budgetBase b (mem_union_right _ bd)
  rw [← ok.high,asize,ok.twinsC a ac] at sb'; rw [ok.twinsC a ac] at sa
  rw [← ok.high,asize,ok.twinsD b bd] at rb'; rw [ok.twinsD b bd] at ra
  have ds : D B.Sᶜ≤2+second := by change D B.Sᶜ+70=(3+second)+_ at sb'; omega
  have dr : D B.Rᶜ≤2+second := by change D B.Rᶜ+70=(3+second)+_ at rb'; omega
  have miss := B.missing_cross G ht
  have anti (x y) (xy : G.Adj x y) (T : Finset V) : n T x+n T y≤T.card := by
    have h := card_le_card (show mask G T x∪mask G T y⊆T from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G ht T xy)] at h
  refine ⟨by omega,by omega,kc,total,by simpa only [Nat.mul_comm (5-second)] using fsum,
    by simpa only [Nat.mul_comm 5] using psum,by simpa only [Nat.mul_comm (8-second)] using qsum,kk,?_,?_,?_,?_,fun x => (miss x).1,?_⟩
  · change 2*e+16*m=(104-2*second)+(∑ x∈B.K, n B.K x)+2*D B.K
    rcases sizes with rfl|rfl <;> omega
  · change D B.P+D B.K+3*(9-2*m)≤2+second; rcases sizes with rfl|rfl <;> omega
  · change D B.Q+D B.K+second*(9-2*m)≤2+second; rcases sizes with rfl|rfl <;> omega
  · have h := dense a b ac bd; change 4*B.P.card≤e+2; omega
  · intro x y xy; exact ⟨anti x y xy B.F,anti x y xy B.P,anti x y xy B.Q,(miss x).2 y xy⟩

theorem admissible (ok : B.Valid G) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) : B.Admissible G :=
  B.admissibleFor G (Or.inl rfl) ok ht order mass cap bad

/-- The sum of the residual row degrees counts each induced edge twice. -/
private theorem induced_volume (T : Finset V) :
    (∑ x∈T, attachments G T x)=2*(G.induce (T : Set V)).edgeFinset.card := by
  classical
  let H := G.induce (T : Set V)
  have degree (x : (T : Set V)) : H.degree x=attachments G T x := by
    let emb := Function.Embedding.subtype (· ∈ (T : Set V))
    have mapped : (H.neighborFinset x).map emb=G.neighborFinset x.val∩T := by
      ext z
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_map.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy),y.prop⟩
      · intro h
        obtain ⟨nz,tz⟩ := mem_inter.mp h
        exact mem_map.mpr ⟨⟨z,tz⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp nz),rfl⟩
    simpa only [card_map,H.card_neighborFinset_eq_degree,attachments] using congrArg card mapped
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [degree] at h
  change (∑ x : T, attachments G T x.val)=2*H.edgeFinset.card at h
  rwa [Finset.sum_coe_sort] at h

/-- When the overlap is five, cutting the union of the two neighborhoods
against its complement suffices if twice the residual edge count plus the
residual degree deficit is at most seven. In particular, zero or one
residual edge always suffices. -/
theorem sparse_remainder_cut (ok : B.Valid G) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9) (overlap : B.F.card=5)
    (sparse : (G.induce (B.K : Set V)).edgeFinset.card≤1 ∨
      2*(G.induce (B.K : Set V)).edgeFinset.card+deficit G B.K≤7) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  have adm := B.admissible G ok ht order mass cap bad
  have vol := induced_volume G B.K
  have row (x : V) : (∑ y∈B.K, mono G (fun _ => true) x y)=attachments G B.K x := by
    simpa only [if_true,one_mul,mask,attachments] using constant_row G (fun _ => true) B.K true (fun _ _ => rfl) x
  have cost : B.score G false false true true (fun _ => true) =
      (∑ z∈B.K, attachments G B.K z)+2*B.crossEdges G := by
    simp [score,lossOn,row,crossEdges,attachments]
  have h := adm.edgeBalance
  rw [overlap] at h
  have budget := adm.leftBudget
  obtain ⟨color,real⟩ := B.realize G ok false false true true (fun _ => true)
  rw [cost] at real
  apply bad; refine ⟨color,?_⟩
  rcases sparse with small|small <;> omega

end FiveHighParts

/-- A failed five-high cut must give an admissible profile for which every
assignment of the block colors and the individual residual colors fails. -/
theorem five_high_profile_obstruction_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ B : FiveHighParts V, B.Valid G ∧ B.Admissible G ∧ ∀ f q u v k, 34<B.score G f q u v k := by
  obtain ⟨B,ok⟩ := five_parts_of_obstruction G ht order mass cap five bad
  refine ⟨B,ok,B.admissible G ok ht order mass cap bad,?_⟩
  intro f q u v k
  obtain ⟨color,h⟩ := B.realize G ok f q u v k
  by_contra! small
  exact bad ⟨color,h.trans_le small⟩

/-- To settle the five-high case it suffices to certify a cut on each admissible profile. -/
theorem five_high_profile_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (cert : ∀ B : FiveHighParts V, B.Valid G → B.Admissible G →
      ∃ f q u v k, B.score G f q u v k≤34) : ∃ c : V → Bool, lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨B,ok,adm,none⟩ := five_high_profile_obstruction_87 G ht order mass cap five bad
  obtain ⟨f,q,u,v,k,good⟩ := cert B ok adm
  exact (Nat.not_lt_of_ge good) (none f q u v k)

#print axioms FiveHighParts.realize
#print axioms FiveHighParts.admissible
#print axioms FiveHighParts.sparse_remainder_cut
#print axioms five_high_profile_obstruction_87
#print axioms five_high_profile_cut_87

private def SixShapes (p q r t i j k : ℕ) : Prop :=
  (p=4 ∧ q=5 ∧ r=5 ∧ t=3 ∧ i=1 ∧ j=1 ∧ k≤2) ∨
  (p=5 ∧ q=4 ∧ r=5 ∧ t=3 ∧ i=1 ∧ j≤2 ∧ k=1) ∨
  (p=5 ∧ q=5 ∧ r=4 ∧ t=3 ∧ i≤2 ∧ j=1 ∧ k=1) ∨
  (p=5 ∧ q=5 ∧ r=5 ∧ t=4 ∧ i=1 ∧ j=1 ∧ k=1)

set_option maxHeartbeats 2200000 in
private theorem six_shapes {p q r t i j k : ℕ} (bounds : TripleBudget 6 p q r t i j k) :
    SixShapes p q r t i j k := by
  obtain ⟨⟨hp,P⟩,⟨hq,Q⟩,⟨hr,R⟩,T,ts,hi,hj,hk,cover,xp,xq,xr,cost⟩ := bounds
  have pl : 2≤p := by omega
  have ql : 2≤q := by omega
  have rl : 2≤r := by omega
  unfold SixShapes
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases t <;>
    norm_num at * <;> omega

/-- At 87 edges, any six-high obstruction has two classes of three high twins.
Their two neighborhoods overlap in four or five vertices. -/
theorem six_nines_two_classes_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∃ a∈A, ∃ b∈A, N a≠N b ∧ (C a).card=3 ∧ (C b).card=3 ∧
      (∀ x∈A, N x=N a ∨ N x=N b) ∧ ((N a∩N b).card=4 ∨ (N a∩N b).card=5) := by
  classical
  intro A N C
  change A.card=6 at six
  let L := Aᶜ
  let m (a b : V) := (N a∩N b).card
  have sixteen : L.card=16 := by simp [L,card_compl,order,six]
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have self (a) (ha : a∈A) : a∈C a := mem_filter.mpr ⟨ha,rfl⟩
  have ia := (obstruction_profile G ht order cap bad).1
  have low (a) (ha : a∈A) : N a⊆L := fun x hx => mem_compl.mpr fun h => ia a ha x h ((G.mem_neighborFinset _ _).mp hx)
  have few : (univ.filter (fun x => G.degree x=9)).card≤6 := six.le
  have capC (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! big
    have sub : C a ⊆ univ.filter (fun b => G.neighborFinset b=G.neighborFinset a) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card sub)))
  have other (a) (ha : a∈A) : ∃ b∈A, N a≠N b := by
    by_contra! same
    have eq : C a=A := filter_true_of_mem fun x hx => (same x hx).symm
    have u := capC a ha; rw [eq] at u; omega
  have shape (a b c) (ha : a∈A) (hb : b∈A) (hc : c∈A) (ab : N a≠N b) (ac : N a≠N c) (bc : N b≠N c) :
      SixShapes (m a b) (m a c) (m b c) ((N a∩N b)∩N c).card (C a).card (C b).card (C c).card ∧
      (N a∪N b)∪N c=L := by
    obtain ⟨B,cardW⟩ := high_triple_budget_87 G ht order mass cap few bad a ha b hb c hc ab ac bc
    change TripleBudget A.card (m a b) (m a c) (m b c) _ _ _ _ at B
    rw [six] at B
    have s : SixShapes (m a b) (m a c) (m b c) ((N a∩N b)∩N c).card (C a).card (C b).card (C c).card := six_shapes B
    refine ⟨s,eq_of_subset_of_card_le (union_subset (union_subset (low a ha) (low b hb)) (low c hc)) ?_⟩
    change ((N a∪N b)∪N c).card+(m a b+m a c+m b c)=27+((N a∩N b)∩N c).card at cardW
    rw [sixteen]; unfold SixShapes at s; omega
  have two : ∃ a∈A, ∃ b∈A, N a≠N b ∧ ∀ x∈A, N x=N a ∨ N x=N b := by
    by_contra! more
    have third (a b) (ha : a∈A) (hb : b∈A) (ab : N a≠N b) : ∃ c∈A, N a≠N c ∧ N b≠N c := by
      obtain ⟨c,hc,ca,cb⟩ := more a ha b hb ab
      exact ⟨c,hc,ca.symm,cb.symm⟩
    -- A repeated class forces the other representatives to have pairwise overlap four.
    have unique (a) (ha : a∈A) : (C a).card=1 := by
      by_contra nu
      have pos := card_pos.mpr ⟨a,self a ha⟩
      obtain ⟨b,hb,ab⟩ := other a ha
      obtain ⟨c,hc,ac,bc⟩ := third a b ha hb ab
      have s := (shape a b c ha hb hc ab ac bc).1
      unfold SixShapes at s
      have ca : (C a).card=2 := by omega
      let U := A\C a
      have high (v) (hv : v∈U) : v∈A := (mem_sdiff.mp hv).1
      have diff (v) (hv : v∈U) : N a≠N v := fun e => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨high v hv,e.symm⟩)
      have single (v) (hv : v∈U) : (C v).card=1 := by
        obtain ⟨z,hz,az,vz⟩ := third a v ha (high v hv) (diff v hv)
        have e := (shape a v z ha (high v hv) hz (diff v hv) az vz).1
        unfold SixShapes at e; omega
      have pair (v w) (hv : v∈U) (hw : w∈U) (vw : v≠w) : N v≠N w := by
        intro e
        exact vw (card_le_one.mp (single v hv).le v (self v (high v hv)) w (mem_filter.mpr ⟨high w hw,e.symm⟩))
      have four (v w) (hv : v∈U) (hw : w∈U) (vw : v≠w) : m v w=4 := by
        have e := (shape a v w ha (high v hv) (high w hw) (diff v hv) (diff w hw) (pair v w hv hw vw)).1
        unfold SixShapes at e; omega
      have size : 2<U.card := by
        change 2<(A\C a).card
        rw [card_sdiff_of_subset (show C a⊆A from filter_subset _ _),six,ca]; decide
      obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp size
      have e := (shape u v w (high u hu) (high v hv) (high w hw) (pair u v hu hv uv)
        (pair u w hu hw uw) (pair v w hv hw vw)).1
      have := four u v hu hv uv; have := four u w hu hw uw
      unfold SixShapes at e; omega
    have diff (a b) (ha : a∈A) (hb : b∈A) (ab : a≠b) : N a≠N b := by
      intro same
      exact ab (card_le_one.mp (unique a ha).le a (self a ha) b (mem_filter.mpr ⟨hb,same.symm⟩))
    -- Six distinct rows omit seven low vertices each. A low vertex can be omitted by at most two rows.
    let f (a y : V) : ℕ := if y∉N a then 1 else 0
    have row (a) (ha : a∈A) : ∑ y∈L, f a y=7 := by
      have eq : L.filter (fun y => y∉N a)=L\N a := by ext; simp
      have sz : (N a).card=9 := (G.card_neighborFinset_eq_degree a).trans (deg a ha)
      simp only [f,sum_boole,Nat.cast_id,eq,card_sdiff_of_subset (low a ha),sixteen,sz]
    have col (y) (hy : y∈L) : ∑ a∈A, f a y≤2 := by
      simp only [f,sum_boole,Nat.cast_id]
      by_contra! many
      obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp many
      obtain ⟨ha,oa⟩ := mem_filter.mp ha
      obtain ⟨hb,ob⟩ := mem_filter.mp hb
      obtain ⟨hc,oc⟩ := mem_filter.mp hc
      have e := (shape a b c ha hb hc (diff a b ha hb ab) (diff a c ha hc ac) (diff b c hb hc bc)).2
      rw [← e] at hy
      exact (mem_union.mp hy).elim (fun h => (mem_union.mp h).elim oa ob) oc
    have counts := sum_le_sum col
    rw [sum_comm, sum_congr rfl row, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, six, sixteen] at counts
    omega
  obtain ⟨a,ha,b,hb,ne,cover⟩ := two
  have di : Disjoint (C a) (C b) := disjoint_left.mpr fun x xa xb => ne ((mem_filter.mp xa).2.symm.trans (mem_filter.mp xb).2)
  have eq : C a∪C b=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have cardSum := card_union_of_disjoint di
  rw [eq,six] at cardSum
  have ca := capC a ha; have cb := capC b hb
  have three : (C b).card=3 := by omega
  refine ⟨a,ha,b,hb,ne,by omega,three,cover,?_⟩
  have upper := (high_pair_cross_edges_87 G ht order mass cap bad few b a (deg b hb) (deg a ha) ne.symm).1
  change m a b≤5 at upper
  have gain := high_switch_budget_87 G ht order mass cap bad a (deg a ha) (C b)
    (fun x hx => mem_compl.mpr fun h => ia a ha x (mem_filter.mp hx).1 ((G.mem_neighborFinset _ _).mp h))
    (fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have dr (x) (hx : x∈C b) : G.degree x=9 := deg x (mem_filter.mp hx).1
  have n (x) (hx : x∈C b) : (mask G (N a) x).card=m a b := by
    change (N x∩N a).card=(N a∩N b).card; rw [(mem_filter.mp hx).2,inter_comm]
  change _+1+(∑ x∈C b, G.degree x)≤A.card+2*(∑ x∈C b, (mask G (N a) x).card) at gain
  rw [sum_congr rfl dr,sum_congr rfl n,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,three,six] at gain
  change m a b=4 ∨ m a b=5
  omega

#print axioms six_nines_two_classes_87

/-- At 87 edges, three different neighborhoods among the six vertices
of maximum degree nine force a cut losing at most seventeen edges. -/
theorem six_nines_three_types_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (types : 3≤((univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  obtain ⟨a,_,b,_,ne,_,_,cover,_⟩ := six_nines_two_classes_87 G ht order mass cap six bad
  have sub : A.image N ⊆ {N a,N b} := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    simpa only [mem_insert,mem_singleton] using cover x hx
  have e := card_le_card sub
  rw [card_pair ne] at e
  change 3≤(A.image N).card at types; omega

#print axioms six_nines_three_types_cut_87

private theorem six_parts_of_obstruction (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ B : FiveHighParts V, B.Valid G 3 := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let C (a : V) := A.filter fun b => N b=N a
  obtain ⟨a,ha,b,hb,ne,three,two,cover,overlap⟩ := six_nines_two_classes_87 G ht order mass cap six bad
  let B : FiveHighParts V := ⟨N a,N b,C a,C b⟩
  have eq : B.A=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have ia := (obstruction_profile G ht order cap bad).1
  refine ⟨B,⟨(fun x hx y hy => neighbor_independent G ht a x y hx hy),
    (fun x hx y hy => neighbor_independent G ht b x y hx hy),?_,?_,(fun x hx => (mem_filter.mp hx).2),
    (fun x hx => (mem_filter.mp hx).2),three,two,?_,?_,overlap,eq⟩⟩
  · rw [eq]; exact Finset.disjoint_left.mpr fun x h hx => (mem_union.mp h).elim
      (fun s => ia a ha x hx ((G.mem_neighborFinset _ _).mp s)) (fun r => ia b hb x hx ((G.mem_neighborFinset _ _).mp r))
  · exact Finset.disjoint_left.mpr fun x hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · exact (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
  · exact (G.card_neighborFinset_eq_degree b).trans (mem_filter.mp hb).2


/-- A six-high counterexample yields a pair of three-vertex twin classes with
explicit row constraints. Every candidate coloring score is attained on G. -/
theorem six_high_profile_obstruction_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ B : FiveHighParts V, B.Valid G 3 ∧ B.Admissible G 3 ∧ ∀ f q u v k, 34<B.score G f q u v k 3 := by
  obtain ⟨B,ok⟩ := six_parts_of_obstruction G ht order mass cap six bad
  refine ⟨B,ok,B.admissibleFor G (Or.inr rfl) ok ht order mass cap bad,?_⟩
  intro f q u v k
  obtain ⟨color,e⟩ := B.realize G ok f q u v k
  by_contra! small
  exact bad ⟨color,e.trans_le small⟩

#print axioms six_high_profile_obstruction_87

private theorem no_seven_small_triple {p q r t i j k : ℕ} (B : TripleBudget 7 p q r t i j k) : False := by
  obtain ⟨⟨_,hp⟩,⟨_,hq⟩,⟨_,hr⟩,_,ts,hi,hj,hk,cover,xp,xq,xr,cost⟩ := B
  have block {u v w : ℕ} (uw : u≤5) (vw : v≤5) (cw : 12+w≤5+u+v) : 4≤(u-w)*(v-w) :=
    Nat.mul_le_mul (show 2≤u-w by omega) (show 2≤v-w by omega)
  have n5p : p≠5 := by intro e; have a := xp e; have b := block hq hr (show 12+t≤5+q+r by omega); omega
  have n5q : q≠5 := by intro e; have a := xq e; have b := block hp hr (show 12+t≤5+p+r by omega); omega
  have n5r : r≠5 := by intro e; have a := xr e; have b := block hp hq (show 12+t≤5+p+q by omega); omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ : p=4 ∧ q=4 ∧ r=4 ∧ t=0 := by omega
  omega

private theorem seven_far_pair_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let close (a b : V) := (N a∩N b).card=6 ∨ (N a∩N b).card=8
    ∀ x∈A, ∀ y∈A, N x≠N y → ¬close x y → (N x∩N y).card≤5 := by
  classical
  intro A N close x hx y hy ne no
  let t := (N x\N y).card
  let m := (N x∩N y).card
  let e := ∑ v∈N x\N y,(G.neighborFinset v∩(N y\N x)).card
  obtain ⟨pos,_,sz,top,_,floor,_⟩ := high_pair_balance_87 G ht order mass cap bad y x
    (mem_filter.mp hy).2 (mem_filter.mp hx).2 ne.symm
  change 0<t at pos; change t+m=9 at sz; change e≤t*t at top
  rw [seven] at floor; change 8*t+_+1≤7+2*e at floor
  change ¬(m=6 ∨ m=8) at no; change m≤5
  by_contra! big
  have two : t=2 := by omega
  rw [two] at top floor; omega

/-- Every triple of distinct high neighborhoods in a seven-high obstruction
contains two with exactly six or eight common neighbors. -/
theorem seven_high_triple_overlap_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let close (a b : V) := (N a∩N b).card=6 ∨ (N a∩N b).card=8
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c → close a b ∨ close a c ∨ close b c := by
  classical
  intro A N close a ha b hb c hc ab ac bc
  have far (x y) (hx : x∈A) (hy : y∈A) (ne : N x≠N y) := seven_far_pair_87 G ht order mass cap seven bad x hx y hy ne
  by_contra! none
  have B := (bounded_high_triple_budget_87 G ht order mass cap bad a ha b hb c hc ab ac bc
    (far a b ha hb ab none.1) (far a c ha hc ac none.2.1) (far b c hb hc bc none.2.2)).1
  rw [seven] at B
  exact no_seven_small_triple B

/-- The two differences of a close pair form a complete bipartite graph.
Their neighborhood union defines a cut losing exactly eighteen edges, and
every vertex outside that union has degree eight or nine. -/
theorem seven_close_pair_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let W := S∪R
    (∀ x∈S\R, ∀ y∈R\S, G.Adj x y) ∧ (∀ z∉W, G.degree z=8 ∨ G.degree z=9) ∧
      lossOn G univ (fun x => decide (x∈W))=36 := by
  classical
  intro S R W
  let P := S\R
  let Q := R\S
  let m := (R∩S).card
  let e := ∑ y∈Q, (G.neighborFinset y∩P).card
  let d := ∑ z∈Wᶜ,(8-G.degree z)
  have sr : S≠R := by
    intro eq; change (S∩R).card=6 ∨ (S∩R).card=8 at close
    rw [eq,inter_self,show R.card=9 from (G.card_neighborFinset_eq_degree b).trans db] at close
    omega
  obtain ⟨_,equal,t,hi,_,floor,identity⟩ := high_pair_balance_87 G ht order mass cap bad a b da db sr
  rw [seven] at floor identity
  change P.card=Q.card at equal; change Q.card+m=9 at t
  change e≤Q.card*Q.card at hi
  change 8*Q.card+d+1≤7+2*e at floor
  change lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*d=34+2*7+4*e at identity
  change (S∩R).card=6 ∨ (S∩R).card=8 at close
  rw [inter_comm S R] at close; change m=6 ∨ m=8 at close
  have casesQ : Q.card=3 ∨ Q.card=1 := by omega
  have facts : e=Q.card*Q.card ∧ d=0 ∧ lossOn G univ (fun x => decide (x∈W))=36 := by
    rcases casesQ with h|h <;> rw [h] at hi floor identity ⊢ <;> omega
  have total : e=∑ _∈Q,P.card := by rw [sum_const,Nat.nsmul_eq_mul,equal]; exact facts.1
  have rows := (sum_eq_sum_iff_of_le (s:=Q) (f:=fun y => (G.neighborFinset y∩P).card) (g:=fun _ => P.card)
    (fun _ _ => card_le_card inter_subset_right)).mp total
  refine ⟨?_,?_,facts.2.2⟩
  · intro x hx y hy
    have eq := eq_of_subset_of_card_le (show G.neighborFinset y∩P⊆P from inter_subset_right) (rows y hy).ge
    have inside : x∈G.neighborFinset y∩P := by rw [eq]; exact hx
    exact ((G.mem_neighborFinset y x).mp (mem_inter.mp inside).1).symm
  · intro z hz
    have low : 8-G.degree z≤d := single_le_sum (f:=fun v => 8-G.degree v) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hz)
    have u := cap z; omega

/-- A seven-high obstruction has a close pair of distinct high vertices. -/
theorem seven_nines_close_pair_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ a b, G.degree a=9 ∧ G.degree b=9 ∧
      ((G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let C (a : V) := A.filter fun x => N x=N a
  have size : A.card=7 := seven
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have small (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! big
    have sub : C a ⊆ univ.filter (fun x => N x=N a) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card sub)))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have miss (T : Finset V) (sz : T.card<7) : ∃ b∈A, b∉T := by
    by_contra! all
    have c := card_le_card (show A⊆T from all); omega
  have ca := small a ha
  obtain ⟨b,hb,nb⟩ := miss (C a) (by omega)
  have ab : N a≠N b := fun eq => nb (mem_filter.mpr ⟨hb,eq.symm⟩)
  have csum := card_union_le (C a) (C b)
  have cb := small b hb
  obtain ⟨c,hc,nc⟩ := miss (C a∪C b) (by omega)
  have ac : N a≠N c := fun eq => nc (mem_union_left _ (mem_filter.mpr ⟨hc,eq.symm⟩))
  have bc : N b≠N c := fun eq => nc (mem_union_right _ (mem_filter.mpr ⟨hc,eq.symm⟩))
  obtain h|h|h := seven_high_triple_overlap_87 G ht order mass cap seven bad a ha b hb c hc ab ac bc
  · exact ⟨a,b,deg a ha,deg b hb,h⟩
  · exact ⟨a,c,deg a ha,deg c hc,h⟩
  · exact ⟨b,c,deg b hb,deg c hc,h⟩

/-- Every graph in the seven-high stratum admits an eighteen-deletion cut. -/
theorem seven_nines_eighteen_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) :
    ∃ c : V → Bool, lossOn G univ c≤36 := by
  by_cases easy : ∃ c : V → Bool, lossOn G univ c≤34
  · obtain ⟨c,h⟩ := easy; exact ⟨c,by omega⟩
  obtain ⟨a,b,da,db,h⟩ := seven_nines_close_pair_87 G ht order mass cap seven easy
  exact ⟨_,(seven_close_pair_cut_87 G ht order mass cap seven easy a b da db h).2.2.le⟩

#print axioms seven_high_triple_overlap_87
#print axioms seven_close_pair_cut_87
#print axioms seven_nines_close_pair_87
#print axioms seven_nines_eighteen_cut_87

omit [Fintype V] in
/-- Three distinct independent sets of the same size cannot have all
three pairs of differences complete to each other across the pair. -/
private theorem no_three_complete_pairs (ht : G.CliqueFree 3) (S R T : Finset V)
    (sr : S≠R) (st : S≠T) (rt : R≠T) (s9 : S.card=9) (r9 : R.card=9) (t9 : T.card=9)
    (isS : Independent G S) (isR : Independent G R) (isT : Independent G T)
    (linkSR : ∀ x∈S\R, ∀ y∈R\S, G.Adj x y)
    (linkST : ∀ x∈S\T, ∀ y∈T\S, G.Adj x y)
    (linkRT : ∀ x∈R\T, ∀ y∈T\R, G.Adj x y) : False := by
  classical
  have outside (X Y Z : Finset V) (xy : X≠Y) (xz : X≠Z) (xx : X.card=9) (yy : Y.card=9) (zz : Z.card=9)
      (ind : Independent G X) (linked : ∀ u∈Y\Z, ∀ v∈Z\Y, G.Adj u v) : ∃ x∈X, x∉Y ∧ x∉Z := by
    by_contra! covered
    obtain ⟨u,ux,uy⟩ := not_subset.mp (show ¬X⊆Y from fun h => xy (eq_of_subset_of_card_le h (by omega)))
    obtain ⟨v,vx,vz⟩ := not_subset.mp (show ¬X⊆Z from fun h => xz (eq_of_subset_of_card_le h (by omega)))
    have uz := covered u ux uy
    have vy : v∈Y := by by_contra n; exact vz (covered v vx n)
    exact ind v vx u ux (linked v (mem_sdiff.mpr ⟨vy,vz⟩) u (mem_sdiff.mpr ⟨uz,uy⟩))
  obtain ⟨x,hx,xr,xt⟩ := outside S R T sr st s9 r9 t9 isS linkRT
  obtain ⟨y,hy,ys,yt⟩ := outside R S T sr.symm rt r9 s9 t9 isR linkST
  obtain ⟨z,hz,zs,zr⟩ := outside T S R st.symm rt.symm t9 s9 r9 isT linkSR
  exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨linkSR x (mem_sdiff.mpr ⟨hx,xr⟩) y (mem_sdiff.mpr ⟨hy,ys⟩),
     linkST x (mem_sdiff.mpr ⟨hx,xt⟩) z (mem_sdiff.mpr ⟨hz,zs⟩),
     linkRT y (mem_sdiff.mpr ⟨hy,yt⟩) z (mem_sdiff.mpr ⟨hz,zr⟩)⟩)

/-- Without a monochromatic triple, each vertex has at most two neighbors of either color. -/
private theorem type_color_degree {α : Type*} [DecidableEq α] (T : Finset α) (color : α → α → Bool)
    (mixed : ∀ x∈T, ∀ y∈T, ∀ z∈T, x≠y → x≠z → y≠z →
      ¬(color x y=color x z ∧ color x z=color y z)) (a : α) (ha : a∈T) (k : Bool) :
    ((T.erase a).filter (fun x => color a x=k)).card≤2 := by
  classical
  let U := T.erase a
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
  have other (u) (hu : u∈U.filter (fun x => color a x=k)) : u∈T ∧ a≠u ∧ color a u=k := by
    obtain ⟨uU,ue⟩ := mem_filter.mp hu
    exact ⟨(mem_erase.mp uU).2,(mem_erase.mp uU).1.symm,ue⟩
  have opposite (u v) (hu : u∈U.filter (fun x => color a x=k)) (hv : v∈U.filter (fun x => color a x=k)) (uv : u≠v) :
      color u v=!k := by
    obtain ⟨um,au,cu⟩ := other u hu; obtain ⟨vm,av,cv⟩ := other v hv
    have no := mixed a ha u um v vm au av uv
    rw [cu,cv] at no
    cases k <;> cases e : color u v <;> simp_all
  have bad := mixed x (other x hx).1 y (other y hy).1 z (other z hz).1 xy xz yz
  have c1 := opposite x y hx hy xy; have c2 := opposite x z hx hz xz; have c3 := opposite y z hy hz yz
  exact bad ⟨c1.trans c2.symm,c2.trans c3.symm⟩

/-- Five distinct neighborhoods among the seven high vertices already suffice
for a seventeen-deletion cut. Close pairs and the remaining pairs define a
two-coloring of the neighborhood types with no monochromatic triple. -/
theorem seven_nines_five_types_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (types : 5≤((univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  let T := A.image N
  let close (S R : Finset V) := (S∩R).card=6 ∨ (S∩R).card=8
  let color (S R : Finset V) := decide (close S R)
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have size (a) (ha : a∈A) : (N a).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg a ha)
  have ind (a) : Independent G (N a) := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have mixed : ∀ S∈T, ∀ R∈T, ∀ Z∈T, S≠R → S≠Z → R≠Z → ¬(color S R=color S Z ∧ color S Z=color R Z) := by
    intro S hS R hR Z hZ sr sz rz same
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hR
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hZ
    have someClose := seven_high_triple_overlap_87 G ht order mass cap seven bad a ha b hb c hc sr sz rz
    change close (N a) (N b) ∨ close (N a) (N c) ∨ close (N b) (N c) at someClose
    have someTrue : color (N a) (N b)=true ∨ color (N a) (N c)=true ∨ color (N b) (N c)=true := by simpa [color] using someClose
    have ab : color (N a) (N b)=true := by rcases someTrue with ab|ac|bc; exact ab; exact same.1.trans ac; exact same.1.trans (same.2.trans bc)
    have ac := same.1.symm.trans ab; have bc := same.2.symm.trans ac
    have link (x y) (hx : x∈A) (hy : y∈A) (yes : color (N x) (N y)=true) :=
      (seven_close_pair_cut_87 G ht order mass cap seven bad x y (deg x hx) (deg y hy) (of_decide_eq_true yes)).1
    exact no_three_complete_pairs G ht (N a) (N b) (N c) sr sz rz (size a ha) (size b hb) (size c hc)
      (ind a) (ind b) (ind c) (link a b ha hb ab) (link a c ha hc ac) (link b c hb hc bc)
  change 5≤T.card at types
  let H (S : Finset V) := (T.erase S).filter (fun Z => color S Z=true)
  have degreeBound (S) (hs : S∈T) : (H S).card≤2 := type_color_degree T color mixed S hs true
  have far (S R) (hs : S∈T) (hr : R∈T) (sr : S≠R) (nc : ¬close S R) : (S∩R).card≤5 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    exact seven_far_pair_87 G ht order mass cap seven bad a ha b hb sr nc
  have card9 (S) (hs : S∈T) : S.card=9 := by obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; exact size a ha
  have low (S) (hs : S∈T) : S⊆Aᶜ := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact fun x hx => mem_compl.mpr fun h => (obstruction_profile G ht order cap bad).1 a ha x h ((G.mem_neighborFinset _ _).mp hx)
  have addH (S Z) (hz : Z∈T) (ne : Z≠S) (linked : close S Z) : Z∈H S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hz⟩,decide_eq_true linked⟩
  -- Two eight-overlap neighbors of S would overlap one another in at least seven.
  have sixPair : ∃ S∈T, ∃ R∈T, S≠R ∧ (S∩R).card=6 := by
    obtain ⟨S,hs⟩ := card_pos.mp (show 0<T.card by omega)
    have two : 1<(H S).card := by
      have bound := type_color_degree T color mixed S hs false
      have split := card_filter_add_card_filter_not (s:=T.erase S) (p:=fun x => color S x=true)
      have eq : (T.erase S).filter (fun x => ¬color S x=true)=(T.erase S).filter (fun x => color S x=false) := by
        ext x; cases e : color S x <;> simp [e]
      rw [eq,card_erase_of_mem hs] at split
      change 1<((T.erase S).filter (fun x => color S x=true)).card
      omega
    obtain ⟨R,hR,Z,hZ,rz⟩ := one_lt_card.mp two
    obtain ⟨re,cr⟩ := mem_filter.mp hR; obtain ⟨ze,cz⟩ := mem_filter.mp hZ
    obtain ⟨rs,hr⟩ := mem_erase.mp re; obtain ⟨zs,hz⟩ := mem_erase.mp ze
    rcases (of_decide_eq_true cr : close S R) with sixR|eightR
    · exact ⟨S,hs,R,hr,rs.symm,sixR⟩
    rcases (of_decide_eq_true cz : close S Z) with sixZ|eightZ
    · exact ⟨S,hs,Z,hz,zs.symm,sixZ⟩
    have notRZ : ¬close R Z := fun yes => mixed S hs R hr Z hz rs.symm zs.symm rz
      ⟨cr.trans cz.symm,cz.trans (decide_eq_true yes).symm⟩
    have five := far R Z hr hz rz notRZ
    have tally := card_union_add_card_inter (S∩R) (S∩Z)
    have union := card_le_card (show (S∩R)∪(S∩Z)⊆S from union_subset inter_subset_left inter_subset_left)
    have common := card_le_card (show (S∩R)∩(S∩Z)⊆R∩Z from fun x h =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp (mem_inter.mp h).2).2⟩)
    rw [card9 S hs] at union; rw [eightR,eightZ] at tally; omega
  obtain ⟨S,hs,R,hr,sr,six⟩ := sixPair
  have comp (Z) (hz : Z∈T) (zs : Z≠S) (zr : Z≠R) : close S Z ∨ close R Z := by
    by_contra! none
    have sz := far S Z hs hz zs.symm none.1; have rz := far R Z hr hz zr.symm none.2
    let W := S∪R
    have union := card_union_add_card_inter S R; rw [card9 S hs,card9 R hr,six] at union
    have twelve : W.card=12 := by dsimp [W]; omega
    have sub : W⊆Aᶜ := union_subset (low S hs) (low R hr)
    have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
    have out := card_le_card (show Z\W⊆Aᶜ\W from fun x hx => mem_sdiff.mpr ⟨low Z hz (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
    rw [card_sdiff_of_subset sub,l15,twelve] at out
    have meet := card_sdiff_add_card_inter Z W; rw [card9 Z hz] at meet
    have many : 6≤(Z∩W).card := by omega
    have off (Y : Finset V) (small : (Y∩Z).card≤5) : ∃ x∈Z∩W, x∉Y := by
      by_contra! incl
      have bound := card_le_card (show Z∩W⊆Y∩Z from fun x hx => mem_inter.mpr ⟨incl x hx,(mem_inter.mp hx).1⟩)
      omega
    obtain ⟨u,hu,ur⟩ := off R rz; obtain ⟨v,hv,vs⟩ := off S sz
    have up : u∈S\R := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hu).2).resolve_right ur,ur⟩
    have vq : v∈R\S := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hv).2).resolve_left vs,vs⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr; obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have link := (seven_close_pair_cut_87 G ht order mass cap seven bad a b (deg a ha) (deg b hb) (Or.inl six)).1
    exact ind c u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 (link u up v vq)
  have cover : T⊆H S∪H R := by
    intro Z hz
    by_cases zs : Z=S
    · subst Z; apply mem_union_right; apply addH R S hs sr
      left; rwa [inter_comm]
    by_cases zr : Z=R
    · subst Z; exact mem_union_left _ (addH S R hr sr.symm (Or.inl six))
    exact (comp Z hz zs zr).elim (fun h => mem_union_left _ (addH S Z hz zs h)) (fun h => mem_union_right _ (addH R Z hz zr h))
  have n := (card_le_card cover).trans (card_union_le (H S) (H R))
  have l := degreeBound S hs; have r := degreeBound R hr; omega

#print axioms seven_nines_five_types_cut_87

omit [Fintype V] in
private theorem meet_one_side (S R Z : Finset V) (ind : Independent G Z)
    (link : ∀ x∈S\R, ∀ y∈R\S, G.Adj x y) : Z∩(S∪R)⊆S ∨ Z∩(S∪R)⊆R := by
  classical
  by_contra! none
  obtain ⟨v,hv,vs⟩ := not_subset.mp none.1
  obtain ⟨u,hu,ur⟩ := not_subset.mp none.2
  have up := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hu).2).resolve_right ur,ur⟩
  have vq := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hv).2).resolve_left vs,vs⟩
  exact ind u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 (link u up v vq)

omit [Fintype V] in
private theorem third_set_covers (L S R Z : Finset V)
    (subS : S⊆L) (subR : R⊆L) (subZ : Z⊆L)
    (fifteen : L.card=15) (s9 : S.card=9) (r9 : R.card=9) (z9 : Z.card=9)
    (sr : (S∩R).card=6) (sz : (S∩Z).card≤6) (rz : (R∩Z).card≤6)
    (ind : Independent G Z) (link : ∀ x∈S\R, ∀ y∈R\S, G.Adj x y) :
    S∪R∪Z=L := by
  classical
  have side := meet_one_side G S R Z ind link
  have meet : (Z∩(S∪R)).card≤6 := by
    rcases side with s|r
    · exact (card_le_card (fun x hx => mem_inter.mpr ⟨s hx,(mem_inter.mp hx).1⟩ : Z∩(S∪R)⊆S∩Z)).trans sz
    · exact (card_le_card (fun x hx => mem_inter.mpr ⟨r hx,(mem_inter.mp hx).1⟩ : Z∩(S∪R)⊆R∩Z)).trans rz
  have h := card_union_add_card_inter S R
  have k := card_union_add_card_inter (S∪R) Z
  rw [inter_comm (S∪R) Z] at k
  exact eq_of_subset_of_card_le (union_subset (union_subset subS subR) subZ) (by omega)

private theorem seven_pair_at_most_six (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (ne : G.neighborFinset a≠G.neighborFinset b)
    (no8 : (G.neighborFinset a∩G.neighborFinset b).card≠8) :
    (G.neighborFinset a∩G.neighborFinset b).card≤6 := by
  by_cases six : (G.neighborFinset a∩G.neighborFinset b).card=6
  · omega
  have h := seven_far_pair_87 G ht order mass cap seven bad a (mem_filter.mpr ⟨mem_univ _,da⟩)
    b (mem_filter.mpr ⟨mem_univ _,db⟩) ne (fun p => p.elim six no8)
  exact h.trans (by decide)

/-- If none of three distinct degree-nine neighborhoods overlaps another in eight
vertices, their union covers all fifteen low vertices of a seven-high obstruction. -/
theorem seven_nines_triple_cover_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
      (N a∩N b).card≠8 → (N a∩N c).card≠8 → (N b∩N c).card≠8 → N a∪N b∪N c=Aᶜ := by
  classical
  intro A N a ha b hb c hc ab ac bc eab eac ebc
  have deg (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have size (x) (hx : x∈A) : (N x).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg x hx)
  have low (x) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h =>
    (obstruction_profile G ht order cap bad).1 x hx y h ((G.mem_neighborFinset x y).mp hy)
  have small (x y) (hx : x∈A) (hy : y∈A) := seven_pair_at_most_six G ht order mass cap seven bad x y (deg x hx) (deg y hy)
  have sab := small a b ha hb ab eab; have sac := small a c ha hc ac eac; have sbc := small b c hb hc bc ebc
  have cover (x y z) (hx : x∈A) (hy : y∈A) (hz : z∈A) (xy : (N x∩N y).card=6)
      (xz : (N x∩N z).card≤6) (yz : (N y∩N z).card≤6) : N x∪N y∪N z=Aᶜ :=
    third_set_covers G _ _ _ _ (low x hx) (low y hy) (low z hz) (by rw [card_compl,order,show A.card=7 from seven])
      (size x hx) (size y hy) (size z hz) xy xz yz
      (fun u hu v hv => neighbor_independent G ht z u v hu hv)
      (seven_close_pair_cut_87 G ht order mass cap seven bad x y (deg x hx) (deg y hy) (Or.inl xy)).1
  rcases seven_high_triple_overlap_87 G ht order mass cap seven bad a ha b hb c hc ab ac bc with ab'|ac'|bc'
  · exact cover a b c ha hb hc (ab'.resolve_right eab) sac sbc
  · have h := cover a c b ha hc hb (ac'.resolve_right eac) sab (by simpa [N,inter_comm] using sbc)
    rwa [union_right_comm] at h
  · have h := cover b c a hb hc ha (bc'.resolve_right ebc)
      (by simpa [N,inter_comm] using sab) (by simpa [N,inter_comm] using sac)
    simpa only [union_assoc,union_left_comm,union_comm] using h

/-- In every seven-high obstruction some low vertex has at least four low
neighbors. Each of its distinct degree-nine neighborhood types therefore
overlaps any other one containing it in exactly eight vertices. -/
theorem seven_nines_low_vertex_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∃ v∈Aᶜ, 4≤(N v∩Aᶜ).card ∧
      ∀ a∈A, ∀ b∈A, v∈N a → v∈N b → N a≠N b → (N a∩N b).card=8 := by
  classical
  intro A N
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have isA := (obstruction_profile G ht order cap bad).1
  have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
  have vol := volume_peel G Aᶜ A disjoint_compl_left
  rw [show Aᶜ∪A=univ by rw [union_comm,union_compl],independent_zero G A isA] at vol
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol
  rw [sum_congr rfl deg,sum_const,show A.card=7 from seven,Nat.nsmul_eq_mul] at vol
  have heavy : ∃ v∈Aᶜ, 4≤(N v∩Aᶜ).card := by
    by_contra! small
    have h := sum_le_sum (s:=Aᶜ) (fun x hx => show (N x∩Aᶜ).card≤3 by have := small x hx; omega)
    rw [sum_const,l15,Nat.nsmul_eq_mul] at h
    change 2*87+0=(∑ x∈Aᶜ,(N x∩Aᶜ).card)+2*(7*9) at vol
    omega
  obtain ⟨v,hv,h4⟩ := heavy
  refine ⟨v,hv,h4,?_⟩
  intro a ha b hb va vb ne
  by_contra eight
  have small := seven_pair_at_most_six G ht order mass cap seven bad a b (deg a ha) (deg b hb) ne eight
  have low (x) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h => isA x hx y h ((G.mem_neighborFinset _ _).mp hy)
  have avoid (x) (hx : v∈N x) : Disjoint (N v∩Aᶜ) (N x) := disjoint_left.mpr fun y hy h =>
    neighbor_independent G ht x v y hx h ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have sep : Disjoint (N v∩Aᶜ) (N a∪N b) := Finset.disjoint_union_right.mpr ⟨avoid a va,avoid b vb⟩
  have bound := card_le_card (union_subset (show N v∩Aᶜ⊆Aᶜ from inter_subset_right) (union_subset (low a ha) (low b hb)))
  rw [card_union_of_disjoint sep,l15] at bound
  have p := card_union_add_card_inter (N a) (N b)
  change (N a∩N b).card≤6 at small
  have ca : (N a).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg a ha)
  have cb : (N b).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg b hb)
  omega

/-- Four distinct high neighborhoods with no pair overlapping in eight are
sufficient for the seventeen-deletion cut, even in the presence of further types. -/
theorem seven_nines_four_types_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (family : Finset (Finset V)) (four : 4≤family.card)
    (high : family⊆(univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x))
    (no8 : ∀ S∈family, ∀ R∈family, S≠R → (S∩R).card≠8) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨v,hv,_,tight⟩ := seven_nines_low_vertex_87 G ht order mass cap seven bad
  let C := family.filter fun S => v∈S
  have one : C.card≤1 := by
    by_contra! big
    obtain ⟨S,hs,R,hr,sr⟩ := one_lt_card.mp big
    obtain ⟨fs,vs⟩ := mem_filter.mp hs; obtain ⟨fr,vr⟩ := mem_filter.mp hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (high fs); obtain ⟨b,hb,rfl⟩ := mem_image.mp (high fr)
    exact no8 _ fs _ fr sr (tight a ha b hb vs vr sr)
  have sz := card_sdiff_of_subset (show C⊆family from filter_subset _ _)
  obtain ⟨S,hs,R,hr,Z,hz,sr,sz',rz⟩ := two_lt_card.mp (show 2<(family\C).card by omega)
  have info (Y) (hy : Y∈family\C) : Y∈family ∧ v∉Y := by
    obtain ⟨fy,cy⟩ := mem_sdiff.mp hy
    exact ⟨fy,fun h => cy (mem_filter.mpr ⟨fy,h⟩)⟩
  obtain ⟨fs,vs⟩ := info S hs; obtain ⟨fr,vr⟩ := info R hr; obtain ⟨fz,vz⟩ := info Z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (high fs); obtain ⟨b,hb,rfl⟩ := mem_image.mp (high fr)
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (high fz)
  have cov := seven_nines_triple_cover_87 G ht order mass cap seven bad a ha b hb c hc sr sz' rz
    (no8 _ fs _ fr sr) (no8 _ fs _ fz sz') (no8 _ fr _ fz rz)
  have inside := cov.ge hv
  exact (mem_union.mp inside).elim (fun h => (mem_union.mp h).elim vs vr) vz

#print axioms seven_nines_triple_cover_87
#print axioms seven_nines_low_vertex_87
#print axioms seven_nines_four_types_cut_87

private theorem seven_path_impossible (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∀ a∈A, ∀ b∈A, ∀ c∈A, (N a∩N b).card=6 → (N c∩N b).card=6 →
      N a∪N b∪N c=Aᶜ → (∀ i∈A, N i=N a ∨ N i=N b ∨ N i=N c) → False := by
  classical
  intro A N a ha b hb c hc ab cb covers types
  let X := N a
  let Z := N b
  let Y := N c
  let P := Aᶜ\(Y∪Z)
  let Q := Aᶜ\(X∪Z)
  let C := A.filter fun i => N i=X
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have nine (i) (hi : i∈A) : (N i).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg i hi)
  have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have low (i) (hi : i∈A) : N i⊆Aᶜ := fun j hj => mem_compl.mpr fun h => ia i hi j h ((G.mem_neighborFinset _ _).mp hj)
  have ix : Independent G X := fun u hu v hv => neighbor_independent G ht a u v hu hv
  have cutY := seven_close_pair_cut_87 G ht order mass cap seven bad c b (deg c hc) (deg b hb) (Or.inl cb)
  have cutX := seven_close_pair_cut_87 G ht order mass cap seven bad a b (deg a ha) (deg b hb) (Or.inl ab)
  change X∪Z∪Y=Aᶜ at covers
  have pX : P⊆X := by
    intro w hw; obtain ⟨hl,off⟩ := mem_sdiff.mp hw
    have h := covers.ge hl
    simp only [mem_union] at h off
    tauto
  have qY : Q⊆Y := by
    intro w hw; obtain ⟨hl,off⟩ := mem_sdiff.mp hw
    exact (mem_union.mp (covers.ge hl)).resolve_left off
  have p3 : P.card=3 := by
    have n := card_union_add_card_inter Y Z
    rw [show Y.card=9 from nine c hc,show Z.card=9 from nine b hb,cb] at n
    have twelve : (Y∪Z).card=12 := by omega
    change (Aᶜ\(Y∪Z)).card=3
    rw [card_sdiff_of_subset (show Y∪Z⊆Aᶜ from union_subset (low c hc) (low b hb)),l15,twelve]
  have p8 (u) (hu : u∈P) : G.degree u=8 := by
    have h := cutY.2.1 u (mem_sdiff.mp hu).2
    have notnine : G.degree u≠9 := fun e => mem_compl.mp (mem_sdiff.mp hu).1 (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact h.resolve_right notnine
  have neighbors (u) (hu : u∈P) : mask G A u=C := by
    ext i
    constructor
    · intro h
      obtain ⟨adj,hi⟩ := mem_inter.mp h
      have ui := (G.mem_neighborFinset i u).mpr ((G.mem_neighborFinset _ _).mp adj).symm
      refine mem_filter.mpr ⟨hi,?_⟩
      rcases types i hi with e|e|e
      · exact e
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_right _ (show u∈N b from e ▸ ui)))
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_left _ (show u∈N c from e ▸ ui)))
    · intro h
      obtain ⟨hi,e⟩ := mem_filter.mp h
      have ui : u∈N i := e ▸ pX hu
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset i u).mp ui).symm,hi⟩
  have c3 : C.card=3 := by
    have ap : Disjoint A P := disjoint_left.mpr (fun _ h hp => mem_compl.mp (mem_sdiff.mp hp).1 h)
    have tr := transfer G A P ap ia (fun u hu v hv => ix u (pX hu) v (pX hv))
    have outside : A∪P=(Y∪Z)ᶜ := by
      ext w
      have notA (hw : w∈A) : w∉Y∪Z := fun h => mem_compl.mp (union_subset (low c hc) (low b hb) h) hw
      simp only [P,mem_union,mem_compl,mem_sdiff] at *
      tauto
    rw [outside,loss_compl_side,sum_congr rfl deg,sum_congr rfl p8,sum_congr rfl (fun u hu => congrArg card (neighbors u hu)),
      sum_const,sum_const,sum_const,show A.card=7 from seven,p3,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mass] at tr
    have cost := cutY.2.2
    change lossOn G univ (fun w => decide (w∈Y∪Z))=36 at cost
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<P.card by omega)
  have edge : ∃ v∈Q, G.Adj u v := by
    by_contra! none
    have sub : mask G Aᶜ u⊆Z\X := by
      intro w hw
      obtain ⟨uw,wl⟩ := mem_inter.mp hw
      have adj := (G.mem_neighborFinset _ _).mp uw
      have wx : w∉X := fun h => ix u (pX hu) w h adj
      refine mem_sdiff.mpr ⟨?_,wx⟩
      by_contra wz
      exact none w (mem_sdiff.mpr ⟨wl,fun h => (mem_union.mp h).elim wx wz⟩) adj
    have bound := card_le_card sub
    have diff := card_sdiff_add_card_inter Z X
    rw [inter_comm Z X,ab,show Z.card=9 from nine b hb] at diff
    have split := mask_add G u A Aᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ u).card=G.degree u by simp [mask],p8 u hu,neighbors u hu,c3] at split
    omega
  obtain ⟨v,hv,uv⟩ := edge
  have full : X∪Y=Aᶜ := by
    apply Subset.antisymm (union_subset (low a ha) (low c hc))
    intro w hw
    by_contra off
    have wx : w∉X := fun e => off (mem_union_left _ e)
    have wy : w∉Y := fun e => off (mem_union_right _ e)
    have wz := (mem_union.mp ((mem_union.mp (covers.ge hw)).resolve_right wy)).resolve_left wx
    have uw := cutX.1 u (mem_sdiff.mpr ⟨pX hu,fun e => (mem_sdiff.mp hu).2 (mem_union_right _ e)⟩)
      w (mem_sdiff.mpr ⟨wz,wx⟩)
    have vw := cutY.1 v (mem_sdiff.mpr ⟨qY hv,fun e => (mem_sdiff.mp hv).2 (mem_union_right _ e)⟩)
      w (mem_sdiff.mpr ⟨wz,wy⟩)
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
  have t := card_union_add_card_inter X Y
  rw [full,l15,show X.card=9 from nine a ha,show Y.card=9 from nine c hc] at t
  have m : (X∩Y).card=3 := by omega
  let B := A.filter fun i => (N i∩Y).card≤4
  have sub : C⊆B := by
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,by rw [e,m]; decide⟩
  let f (i : V) := 9-2*(N i∩Y).card
  have gain := sum_le_sum_of_subset (f:=f) sub
  have val (i) (hi : i∈C) : f i=3 := by simp [f,(mem_filter.mp hi).2,m]
  rw [sum_congr rfl val,sum_const,c3,Nat.nsmul_eq_mul] at gain
  have bound := high_overlap_budget_87 G ht order mass cap bad c (deg c hc)
  change _+1+(∑ i∈B,f i)≤A.card at bound
  change A.card=7 at seven
  omega

/-- With seven vertices of degree nine, a counterexample at 87 edges must have
two open neighborhoods meeting in eight vertices. -/
theorem seven_nines_no_eight_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (no8 : ∀ a b, G.degree a=9 → G.degree b=9 → (G.neighborFinset a∩G.neighborFinset b).card≠8) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let A := univ.filter fun x => G.degree x=9
  let T := A.image N
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have not8 (x y) (hx : x∈A) (hy : y∈A) := no8 x y (deg x hx) (deg y hy)
  by_cases four : 4≤T.card
  · apply bad (seven_nines_four_types_cut_87 G ht order mass cap seven T four Subset.rfl ?_)
    intro S hs R hr _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs; obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact not8 x y hx hy
  obtain ⟨a,b,da,db,pair⟩ := seven_nines_close_pair_87 G ht order mass cap seven bad
  have ab : (N a∩N b).card=6 := pair.resolve_right (no8 a b da db)
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have size (i) (hi : i∈A) : (N i).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg i hi)
  have ab' : N a≠N b := by intro e; rw [e,inter_self,size b hb] at ab; contradiction
  let C (i : V) := A.filter fun x => N x=N i
  have small (i) (hi : i∈A) : (C i).card≤3 := by
    by_contra! big
    have sub : C i⊆univ.filter (fun x => N x=N i) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) i (deg i hi) (big.trans_le (card_le_card sub)))
  have third : ∃ c∈A, N c≠N a ∧ N c≠N b := by
    by_contra! no
    have sub : A⊆C a∪C b := by
      intro i hi
      by_cases eq : N i=N a
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,eq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,no i hi eq⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have sa := small a ha; have sb := small b hb
    change A.card=7 at seven; omega
  obtain ⟨c,hc,ca,cb⟩ := third
  have cov := seven_nines_triple_cover_87 G ht order mass cap seven bad a ha b hb c hc ab' ca.symm cb.symm
    (not8 a b ha hb) (not8 a c ha hc) (not8 b c hb hc)
  change N a∪N b∪N c=Aᶜ at cov
  let U : Finset (Finset V) := {N a,N b,N c}
  have exactT : U=T := by
    have hna : N a∉({N b,N c}:Finset (Finset V)) := by simp [ab',ca.symm]
    have three : U.card=3 := by simp [U,hna,cb.symm]
    have memT (i) (hi : i∈A) : N i∈T := mem_image_of_mem _ hi
    exact eq_of_subset_of_card_le (insert_subset (memT a ha) (insert_subset (memT b hb) (singleton_subset_iff.mpr (memT c hc)))) (by omega)
  have types (i) (hi : i∈A) : N i=N a ∨ N i=N b ∨ N i=N c := by
    have mem : N i∈U := exactT.ge (mem_image_of_mem _ hi)
    simpa [U] using mem
  let W := N a∪N b
  have twelve : W.card=12 := by
    have k := card_union_add_card_inter (N a) (N b)
    rw [size a ha,size b hb,ab] at k; change (N a∪N b).card=12; omega
  have count := card_union_add_card_inter W (N c)
  rw [show W∪N c=Aᶜ from cov,card_compl,order,show A.card=7 from seven,twelve,size c hc] at count
  have meet : (N c∩W).card=6 := by rw [inter_comm]; omega
  have link := (seven_close_pair_cut_87 G ht order mass cap seven bad a b da db (Or.inl ab)).1
  have side := meet_one_side G (N a) (N b) (N c) (fun x hx y hy => neighbor_independent G ht c x y hx hy) link
  have six (i) (hi : i∈A) (ci : N c≠N i) (incl : N c∩W⊆N i) : (N c∩N i).card=6 := by
    have sub : N c∩W⊆N c∩N i := fun x h => mem_inter.mpr ⟨(mem_inter.mp h).1,incl h⟩
    have lo := card_le_card sub
    have up := seven_pair_at_most_six G ht order mass cap seven bad c i (deg c hc) (deg i hi) ci (not8 c i hc hi)
    change (N c∩N i).card≤6 at up; omega
  rcases side with s|r
  · apply seven_path_impossible G ht order mass cap seven bad b hb a ha c hc (by simpa [inter_comm] using ab) (six a ha ca s)
    · simpa only [union_assoc,union_left_comm,union_comm,N] using cov
    · intro i hi; simpa only [or_left_comm,or_comm,or_assoc,N] using types i hi
  · exact seven_path_impossible G ht order mass cap seven bad a ha b hb c hc ab (six b hb cb r) cov types

#print axioms seven_nines_no_eight_cut_87

private theorem eight_residual_budget (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (eight : (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    4≤(A.filter (fun i => ¬G.neighborFinset i⊆W)).card ∧
    let K := Aᶜ\W
    K.card=5 ∧ 14≤(∑ i∈A,(mask G K i).card) ∧ ∀ k∈K,(mask G A k).card≤4 := by
  classical
  intro A W
  let K := Aᶜ\W
  let outside := A.filter fun i => ¬G.neighborFinset i⊆W
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have ia := (obstruction_profile G ht order cap bad).1
  have low (i) (di : G.degree i=9) : G.neighborFinset i⊆Aᶜ := fun x hx => mem_compl.mpr fun h =>
    ia i (mem_filter.mpr ⟨mem_univ _,di⟩) x h ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (low a da) (low b db)
  have ten : W.card=10 := by
    have h := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db,eight] at h
    dsimp [W]; omega
  have k5 : K.card=5 := by
    change (Aᶜ\W).card=5
    rw [card_sdiff_of_subset wl,card_compl,order,show A.card=7 from seven,ten]
  have parts : Wᶜ=A∪K := by
    ext x
    have off (h : x∈A) : x∉W := fun m => mem_compl.mp (wl m) h
    simp only [K,mem_sdiff,mem_union,mem_compl]; tauto
  have dis : Disjoint A K := disjoint_left.mpr (fun _ ha hk => mem_compl.mp (mem_sdiff.mp hk).1 ha)
  have close := seven_close_pair_cut_87 G ht order mass cap seven bad a b da db (Or.inr eight)
  have cost : lossOn G univ (fun x => decide (x∈W))=36 := close.2.2
  let n (x : V) := (mask G W x).card
  have tally := general_cut G Wᶜ
  rw [loss_compl_side,cost,mass] at tally
  simp only [sdiff_eq_inter_compl,compl_compl] at tally
  change 36+2*(∑ x∈Wᶜ,n x)=2*87 at tally
  rw [parts,sum_union dis] at tally
  have low4 (x) (hx : x∈K) : 4≤n x := by
    have xw := (mem_sdiff.mp hx).2
    have d := close.2.1 x xw
    have s := tight_single G bad cost.le xw
    change G.degree x≤2*n x at s; omega
  have lows := sum_le_sum low4
  rw [sum_const,k5,Nat.nsmul_eq_mul] at lows
  have sub : outside⊆A := filter_subset _ _
  have highCost (x) (hx : x∈outside) : 5≤n x := by
    have dx := deg x (sub hx)
    have h := tight_single G bad cost.le (show x∉W from fun h => mem_compl.mp (wl h) (sub hx))
    change G.degree x≤2*n x at h; omega
  have insideCost (x) (hx : x∈A\outside) : n x=9 := by
    have xa := (mem_sdiff.mp hx).1
    have incl : G.neighborFinset x⊆W := by by_contra no; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨xa,no⟩)
    change (G.neighborFinset x∩W).card=9
    rw [inter_eq_left.mpr incl,G.card_neighborFinset_eq_degree,deg x xa]
  have hCost := sum_le_sum highCost
  rw [sum_const,Nat.nsmul_eq_mul] at hCost
  have split := sum_sdiff sub (f:=n)
  rw [sum_congr rfl insideCost,sum_const,card_sdiff_of_subset sub,show A.card=7 from seven,Nat.nsmul_eq_mul] at split
  refine ⟨by change 4≤outside.card; omega,k5,?_,?_⟩
  · have cover : W∪K=Aᶜ := union_sdiff_of_subset wl
    have dw : Disjoint W K := disjoint_left.mpr (fun _ hw hk => (mem_sdiff.mp hk).2 hw)
    have row (i) (hi : i∈A) : n i+(mask G K i).card=9 := by
      have sum := mask_add G i W K dw
      rw [cover,show mask G Aᶜ i=G.neighborFinset i from inter_eq_left.mpr (low i (deg i hi)),
        G.card_neighborFinset_eq_degree,deg i hi] at sum
      exact sum.symm
    have sum := sum_congr (s₁:=A) rfl row
    rw [sum_add_distrib,sum_const,show A.card=7 from seven,Nat.nsmul_eq_mul] at sum
    change 14≤∑ i∈A,(mask G K i).card; omega
  · intro k hk
    have d := close.2.1 k (mem_sdiff.mp hk).2
    have lo := low4 k hk
    have sum := mask_add G k W Wᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ k).card=G.degree k by simp [mask]] at sum
    have sub : A⊆Wᶜ := fun i hi => mem_compl.mpr fun h => mem_compl.mp (wl h) hi
    have bound := card_le_card (show mask G A k⊆mask G Wᶜ k from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)
    have notnine : G.degree k≠9 := fun h => mem_compl.mp (mem_sdiff.mp hk).1 (mem_filter.mpr ⟨mem_univ _,h⟩)
    change 4≤(mask G W k).card at lo; omega

/-- At an overlap-eight pair, at least four of the seven high vertices
have a neighbor beyond the union of the two neighborhoods. -/
theorem seven_nines_eight_outside_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (eight : (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    4≤(A.filter (fun i => ¬G.neighborFinset i⊆W)).card :=
  (eight_residual_budget G ht order mass cap seven bad a b da db eight).1

/-- A possible seven-high obstruction now has exactly four distinct
neighborhoods. In particular the target holds for every three-type graph. -/
theorem seven_nines_exactly_four_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    (A.image (fun i => G.neighborFinset i)).card=4 ∧
      ∃ a∈A, ∃ b∈A, (G.neighborFinset a∩G.neighborFinset b).card=8 := by
  classical
  intro A
  let N (i : V) := G.neighborFinset i
  let T := A.image N
  have exists8 : ∃ a b, G.degree a=9 ∧ G.degree b=9 ∧ (N a∩N b).card=8 := by
    by_contra! no
    exact bad (seven_nines_no_eight_cut_87 G ht order mass cap seven no)
  obtain ⟨a,b,da,db,eight⟩ := exists8
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  refine ⟨?_,a,ha,b,hb,eight⟩
  have up : T.card≤4 := by
    by_contra! h
    exact bad (seven_nines_five_types_cut_87 G ht order mass cap seven h)
  let W := N a∪N b
  let D := A.filter fun i => ¬N i⊆W
  have many : 4≤D.card := seven_nines_eight_outside_87 G ht order mass cap seven bad a b da db eight
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<D.card by omega)
  let F := univ.filter fun i => N i=N c
  have few : F.card≤3 := by
    by_contra! h
    exact bad (four_common_nines_cut G ht order (by omega) c (mem_filter.mp (mem_filter.mp hc).1).2 h)
  have diff : ∃ e∈D, N e≠N c := by
    by_contra! all
    have bound := card_le_card (show D⊆F from fun i hi => mem_filter.mpr ⟨mem_univ _,all i hi⟩)
    omega
  obtain ⟨e,he,ec⟩ := diff
  have neq (i) (hi : i∈D) : N i≠N a ∧ N i≠N b := by
    have no := (mem_filter.mp hi).2
    exact ⟨fun h => no (h ▸ subset_union_left),fun h => no (h ▸ subset_union_right)⟩
  have ab : N a≠N b := by
    intro h; rw [h,inter_self,show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db] at eight
    contradiction
  let U : Finset (Finset V) := {N e,N c,N a,N b}
  have four : U.card=4 := by
    simp [U,ec,(neq e he).1,(neq e he).2,(neq c hc).1,(neq c hc).2,ab]
  have sub : U⊆T := insert_subset (mem_image_of_mem _ (mem_filter.mp he).1) (insert_subset (mem_image_of_mem _ (mem_filter.mp hc).1)
    (insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))))
  have lo := card_le_card sub; change T.card=4; omega

#print axioms seven_nines_eight_outside_87
#print axioms seven_nines_exactly_four_87

private theorem six_pair_dominates (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b c : V) (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9)
    (six : (G.neighborFinset a∩G.neighborFinset b).card=6) :
    6≤(G.neighborFinset a∩G.neighborFinset c).card ∨ 6≤(G.neighborFinset b∩G.neighborFinset c).card := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N (i : V) := G.neighborFinset i
  let W := N a∪N b
  have low (i) (di : G.degree i=9) : N i⊆Aᶜ := fun x hx => mem_compl.mpr fun h =>
    (obstruction_profile G ht order cap bad).1 i (mem_filter.mpr ⟨mem_univ _,di⟩) x h ((G.mem_neighborFinset _ _).mp hx)
  have k := card_union_add_card_inter (N a) (N b)
  rw [show (N a).card=9 from (G.card_neighborFinset_eq_degree _).trans da,
      show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db,six] at k
  have join := card_union_add_card_inter W (N c)
  have bound := card_le_card (show W∪N c⊆Aᶜ from union_subset (union_subset (low a da) (low b db)) (low c dc))
  rw [card_compl,order,show A.card=7 from seven] at bound
  rw [show W.card=12 by dsimp [W]; omega,show (N c).card=9 from (G.card_neighborFinset_eq_degree _).trans dc,inter_comm W (N c)] at join
  have much : 6≤(N c∩W).card := by omega
  have side := meet_one_side G (N a) (N b) (N c) (fun x hx y hy => neighbor_independent G ht c x y hx hy)
    (seven_close_pair_cut_87 G ht order mass cap seven bad a b da db (Or.inl six)).1
  have le (S : Finset V) (incl : N c∩W⊆S) : 6≤(S∩N c).card :=
    much.trans (card_le_card fun x hx => mem_inter.mpr ⟨incl hx,(mem_inter.mp hx).1⟩)
  exact side.imp (le _) (le _)

set_option maxHeartbeats 1000000 in
/-- Every triangle-free graph on 22 vertices with 87 edges, maximum degree
at most nine and exactly seven vertices of degree nine admits the target cut. -/
theorem seven_nines_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  by_contra bad
  let N (i : V) := G.neighborFinset i
  let A := univ.filter fun x => G.degree x=9
  let T := A.image N
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  obtain ⟨four,a,ha,b,hb,eight⟩ := seven_nines_exactly_four_87 G ht order mass cap seven bad
  change T.card=4 at four
  change (N a∩N b).card=8 at eight
  have ab : N a≠N b := by
    intro e; rw [e,inter_self,show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans (deg b hb)] at eight
    contradiction
  let W := N a∪N b
  let K := Aᶜ\W
  let D := A.filter fun i => ¬N i⊆W
  obtain ⟨many,k5,inc,perLow⟩ := eight_residual_budget G ht order mass cap seven bad a b (deg a ha) (deg b hb) eight
  change 4≤D.card at many; change K.card=5 at k5
  change 14≤∑ i∈A,(mask G K i).card at inc
  change ∀ k∈K,(mask G A k).card≤4 at perLow
  have memT (i) (hi : i∈A) : N i∈T := mem_image_of_mem _ hi
  let first : Finset (Finset V) := {N a,N b}
  have sfirst : first⊆T := insert_subset (memT a ha) (singleton_subset_iff.mpr (memT b hb))
  have rest := card_sdiff_of_subset sfirst
  rw [four,show first.card=2 from card_pair ab] at rest
  obtain ⟨S,hs,R,hr,sr⟩ := one_lt_card.mp (show 1<(T\first).card by omega)
  obtain ⟨st,so⟩ := mem_sdiff.mp hs; obtain ⟨rt,ro⟩ := mem_sdiff.mp hr
  obtain ⟨c,hc,rfl⟩ := mem_image.mp st; obtain ⟨d,hd,rfl⟩ := mem_image.mp rt
  have ca : N c≠N a := fun e => so (e ▸ mem_insert_self _ _)
  have cb : N c≠N b := fun e => so (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have da : N d≠N a := fun e => ro (e ▸ mem_insert_self _ _)
  have db : N d≠N b := fun e => ro (e ▸ mem_insert_of_mem (mem_singleton_self _))
  let U : Finset (Finset V) := {N c,N d,N a,N b}
  have u4 : U.card=4 := by simp [U,sr,ca,cb,da,db,ab]
  have subU : U⊆T := insert_subset (memT c hc) (insert_subset (memT d hd) sfirst)
  have eqU := eq_of_subset_of_card_le subU (show T.card≤U.card by omega)
  have types (i) (hi : i∈A) : N i=N c ∨ N i=N d ∨ N i=N a ∨ N i=N b := by
    have h : N i∈U := eqU.ge (memT i hi)
    simpa [U] using h
  let C := A.filter fun i => N i=N c
  let B := A.filter fun i => N i=N d
  have cd : Disjoint C B := disjoint_left.mpr fun i hi hj => sr ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have included : D⊆C∪B := by
    intro i hi
    obtain ⟨ai,out⟩ := mem_filter.mp hi
    rcases types i ai with e|e|e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨ai,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ai,e⟩)
    · exact False.elim (out (e ▸ subset_union_left))
    · exact False.elim (out (e ▸ subset_union_right))
  have subAB : C∪B⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have not8 : (N c∩N d).card≠8 := by
    intro e
    let E := A.filter fun i => ¬N i⊆N c∪N d
    have hi : 4≤E.card := seven_nines_eight_outside_87 G ht order mass cap seven bad c d (deg c hc) (deg d hd) e
    have subE : E⊆A\D := by
      intro i ih
      obtain ⟨ai,out⟩ := mem_filter.mp ih
      refine mem_sdiff.mpr ⟨ai,fun dm => ?_⟩
      rcases mem_union.mp (included dm) with ic|ib
      · exact out ((mem_filter.mp ic).2 ▸ subset_union_left)
      · exact out ((mem_filter.mp ib).2 ▸ subset_union_right)
    have bound := card_le_card subE
    rw [card_sdiff_of_subset (show D⊆A from filter_subset _ _),show A.card=7 from seven] at bound; omega
  let close (x y : V) := (N x∩N y).card=6 ∨ (N x∩N y).card=8
  have next (i) (hi : i∈A) (ci : N c≠N i) (di : N d≠N i) : close c i ∨ close d i := by
    by_contra! none
    have tr := seven_high_triple_overlap_87 G ht order mass cap seven bad c hc d hd i hi sr ci di
    change close c d ∨ close c i ∨ close d i at tr
    have six := ((tr.resolve_right (fun h => h.elim none.1 none.2)) : close c d).resolve_right not8
    have dom := six_pair_dominates G ht order mass cap seven bad c d i (deg c hc) (deg d hd) (deg i hi) six
    have lo := seven_far_pair_87 G ht order mass cap seven bad c hc i hi ci none.1
    have ro' := seven_far_pair_87 G ht order mass cap seven bad d hd i hi di none.2
    omega
  have tri (i) (hi : i∈A) (ia : N i≠N a) (ib : N i≠N b) : ¬(close i a ∧ close i b) := by
    rintro ⟨left,right⟩
    have sz (x) (hx : x∈A) : (N x).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg x hx)
    have ind (x) : Independent G (N x) := fun u hu v hv => neighbor_independent G ht x u v hu hv
    have link (x y) (hx : x∈A) (hy : y∈A) (yes : close x y) := (seven_close_pair_cut_87 G ht order mass cap seven bad x y (deg x hx) (deg y hy) yes).1
    exact no_three_complete_pairs G ht (N i) (N a) (N b) ia ib ab (sz i hi) (sz a ha) (sz b hb)
      (ind i) (ind a) (ind b) (link i a hi ha left) (link i b hi hb right) (link a b ha hb (Or.inr eight))
  have one := next a ha ca da; have two := next b hb cb db
  have touches : (close c a ∨ close c b) ∧ (close d a ∨ close d b) := by
    constructor
    · by_contra miss
      exact tri d hd da db ⟨one.resolve_left (fun h => miss (Or.inl h)),two.resolve_left (fun h => miss (Or.inr h))⟩
    · by_contra miss
      exact tri c hc ca cb ⟨one.resolve_right (fun h => miss (Or.inl h)),two.resolve_right (fun h => miss (Or.inr h))⟩
  have smallK (x) (hx : x∈A) (linked : close x a ∨ close x b) : (mask G K x).card≤3 := by
    have sub : N x∩K⊆N x\W := fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,(mem_sdiff.mp (mem_inter.mp hi).2).2⟩
    have bound := card_le_card sub
    have n := card_sdiff_add_card_inter (N x) W
    rw [show (N x).card=9 from (G.card_neighborFinset_eq_degree _).trans (deg x hx)] at n
    have f (y) (subY : N y⊆W) (l : close x y) : 6≤(N x∩W).card :=
      (show 6≤(N x∩N y).card by rcases l with h|h <;> omega).trans (card_le_card (show N x∩N y⊆N x∩W from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, subY (mem_inter.mp h).2⟩))
    have min := linked.elim (f a subset_union_left) (f b subset_union_right)
    change (N x∩K).card≤3; omega
  let u := (mask G K c).card
  let v := (mask G K d).card
  have u3 : u≤3 := smallK c hc touches.1
  have v3 : v≤3 := smallK d hd touches.2
  have groups (i) (hi : i∈A) : (A.filter fun x => N x=N i).card≤3 := by
    by_contra! big
    have sub : A.filter (fun x => N x=N i)⊆univ.filter (fun x => N x=N i) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) i (deg i hi) (big.trans_le (card_le_card sub)))
  have hc3 : C.card≤3 := groups c hc
  have hb3 : B.card≤3 := groups d hd
  have outsideFirst : C.card+B.card≤5 := by
    have disj : Disjoint ({a,b}:Finset V) (C∪B) := by
      apply Finset.disjoint_left.mpr
      intro i hi h
      have t := mem_union.mp h
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact t.elim (fun k => ca (mem_filter.mp k).2.symm) (fun k => da (mem_filter.mp k).2.symm)
      · exact t.elim (fun k => cb (mem_filter.mp k).2.symm) (fun k => db (mem_filter.mp k).2.symm)
    have sub := card_le_card (union_subset (insert_subset ha (singleton_subset_iff.mpr hb)) subAB)
    rw [card_union_of_disjoint disj,card_union_of_disjoint cd,card_pair (fun e => ab (congrArg N e)),show A.card=7 from seven] at sub; omega
  have attach (i) (hi : i∈A\(C∪B)) : (mask G K i).card=0 := by
    obtain ⟨ai,out⟩ := mem_sdiff.mp hi
    have incl : N i⊆W := by
      by_contra no; exact out (included (mem_filter.mpr ⟨ai,no⟩))
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro x h; exact (mem_sdiff.mp (mem_inter.mp h).2).2 (incl (mem_inter.mp h).1)
  have split := sum_sdiff subAB (f:=fun i => (mask G K i).card)
  rw [sum_eq_zero attach,zero_add,sum_union cd,
      sum_congr rfl (fun i hi => show (mask G K i).card=u by change (N i∩K).card=(N c∩K).card; rw [(mem_filter.mp hi).2]),
      sum_congr rfl (fun i hi => show (mask G K i).card=v by change (N i∩K).card=(N d∩K).card; rw [(mem_filter.mp hi).2]),
      sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at split
  have sizes : C.card+B.card=5 ∧ u=3 ∧ v=3 := by
    have upper := Nat.add_le_add (Nat.mul_le_mul_left C.card u3) (Nat.mul_le_mul_left B.card v3)
    have uc : u=3 := by
      by_contra ne
      have upper' := Nat.add_le_add (Nat.mul_le_mul_left C.card (show u≤2 by omega)) (Nat.mul_le_mul_left B.card v3)
      omega
    have vc : v=3 := by
      by_contra ne
      have upper' := Nat.add_le_add (Nat.mul_le_mul_left C.card u3) (Nat.mul_le_mul_left B.card (show v≤2 by omega))
      omega
    exact ⟨by omega,uc,vc⟩
  have common : ∃ k∈mask G K c, k∈mask G K d := by
    by_contra! no
    have disj : Disjoint (mask G K c) (mask G K d) := disjoint_left.mpr no
    have bound := card_le_card (union_subset (show mask G K c⊆K from inter_subset_right) (show mask G K d⊆K from inter_subset_right))
    rw [card_union_of_disjoint disj,k5] at bound; change u+v≤5 at bound; omega
  obtain ⟨k,kc,kd⟩ := common
  have inRow (i) (ai : i∈A) (nk : k∈N i) : i∈mask G A k := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp nk).symm,ai⟩
  have all : C∪B⊆mask G A k := by
    intro i hi
    rcases mem_union.mp hi with ic|ib
    · exact inRow i (mem_filter.mp ic).1 ((mem_filter.mp ic).2 ▸ (show k∈N c from (mem_inter.mp kc).1))
    · exact inRow i (mem_filter.mp ib).1 ((mem_filter.mp ib).2 ▸ (show k∈N d from (mem_inter.mp kd).1))
  have bound := (card_le_card all).trans (perLow k (mem_inter.mp kc).2)
  rw [card_union_of_disjoint cd] at bound; omega

#print axioms seven_nines_cut_87

private theorem cover_requires_five (T H : Finset V) (hT : H⊆T)
    (vol : (∑ x∈T,(mask G T x).card)=36) (cap : ∀ x∈T,(mask G T x).card≤4)
    (ind : Independent G (T\H)) : 5≤H.card := by
  classical
  have dis : Disjoint (T\H) H := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have p := volume_peel G (T\H) H dis
  rw [show T\H∪H=T by rw [union_comm,union_sdiff_of_subset hT],vol,independent_zero G _ ind] at p
  have b := sum_le_sum (s:=H) (fun x hx => cap x (hT hx))
  rw [sum_const,Nat.nsmul_eq_mul] at b; omega

/-- Distinct independent eight-sets in a subquartic thirteen-vertex graph
with eighteen edges miss at most one vertex in common. -/
private theorem eight_set_complements (T P R : Finset V) (thirteen : T.card=13)
    (vol : (∑ x∈T,(mask G T x).card)=36) (cap : ∀ x∈T,(mask G T x).card≤4)
    (pt : P⊆T) (rt : R⊆T) (p8 : P.card=8) (r8 : R.card=8)
    (ip : Independent G P) (ir : Independent G R) (ne : P≠R) :
    ((T\P)∩(T\R)).card≤1 := by
  classical
  let U := P∪R
  let O := T\U
  let D := R\P
  let j := D.card
  have ut : U⊆T := union_subset pt rt
  have di : Disjoint P D := disjoint_left.mpr fun _ hp hd => (mem_sdiff.mp hd).2 hp
  have pd : P∪D=U := by ext x; simp [D,U]
  have id' : Independent G D := fun x hx y hy => ir x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have den := volume_union G P D di
  rw [pd,independent_zero G P ip,independent_zero G D id'] at den
  have diff := card_sdiff_add_card_inter P R
  have other := card_sdiff_add_card_inter R P; rw [inter_comm R P] at other
  have equal : (P\R).card=j := by change (P\R).card=(R\P).card; omega
  have rows := sum_le_sum (s:=D) (fun x hx => (card_le_card (show mask G P x⊆P\R from fun y hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun yr => ir x (mem_sdiff.mp hx).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩)).trans_eq equal)
  rw [sum_const,Nat.nsmul_eq_mul] at rows
  have peel := volume_peel G U O (disjoint_left.mpr fun _ hu ho => (mem_sdiff.mp ho).2 hu)
  rw [show U∪O=T from union_sdiff_of_subset ut,vol] at peel
  have capO := sum_le_sum (s:=O) (fun x hx => cap x (mem_sdiff.mp hx).1)
  rw [sum_const,Nat.nsmul_eq_mul] at capO
  have count : U.card=P.card+j := pd ▸ card_union_of_disjoint di
  have size : O.card+U.card=T.card := card_sdiff_add_card_eq_card ut
  have cross : (∑ x∈D,(mask G P x).card)≤j*j := rows
  have pos : j≠0 := by
    intro zero
    have sub : R⊆P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
    exact ne (eq_of_subset_of_card_le sub (by omega)).symm
  have sets : (T\P)∩(T\R)=O := by ext x; simp [O,U]; tauto
  rw [sets]
  by_contra! large
  have budget : 36≤2*(j*j)+2*(O.card*4) := by omega
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h <;> rw [h] at budget <;> omega

private theorem at_most_two_eight_sets (T : Finset V) (thirteen : T.card=13)
    (vol : (∑ x∈T,(mask G T x).card)=36) (cap : ∀ x∈T,(mask G T x).card≤4)
    (P R S : Finset V) (pt : P⊆T) (rt : R⊆T) (st : S⊆T)
    (p8 : P.card=8) (r8 : R.card=8) (s8 : S.card=8)
    (ip : Independent G P) (ir : Independent G R) (is' : Independent G S) :
    P=R ∨ P=S ∨ R=S := by
  classical
  by_contra! ne
  let X := T\P
  let Y := T\R
  let Z := T\S
  let H := (X∩Y)∪(X∩Z)∪(Y∩Z)
  have xy := eight_set_complements G T P R thirteen vol cap pt rt p8 r8 ip ir ne.1
  have xz := eight_set_complements G T P S thirteen vol cap pt st p8 s8 ip is' ne.2.1
  have yz := eight_set_complements G T R S thirteen vol cap rt st r8 s8 ir is' ne.2.2
  change (X∩Y).card≤1 at xy; change (X∩Z).card≤1 at xz; change (Y∩Z).card≤1 at yz
  have h1 := card_union_le (X∩Y) (X∩Z)
  have h2 := card_union_le ((X∩Y)∪(X∩Z)) (Y∩Z)
  have small : H.card≤3 := by dsimp [H]; omega
  have sub : H⊆T := union_subset (union_subset (inter_subset_left.trans sdiff_subset)
    (inter_subset_left.trans sdiff_subset)) (inter_subset_left.trans sdiff_subset)
  have ind : Independent G (T\H) := by
    intro x hx y hy edge
    have xt := (mem_sdiff.mp hx).1; have yt := (mem_sdiff.mp hy).1
    have outside (A : Finset V) (ia : Independent G A) : x∈T\A ∨ y∈T\A := by
      by_cases xa : x∈A
      · exact Or.inr (mem_sdiff.mpr ⟨yt,fun ya => ia x xa y ya edge⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨xt,xa⟩)
    have p : x∈X ∨ y∈X := outside P ip
    have r : x∈Y ∨ y∈Y := outside R ir
    have s : x∈Z ∨ y∈Z := outside S is'
    have nx := (mem_sdiff.mp hx).2; have ny := (mem_sdiff.mp hy).2
    simp only [H,mem_union,mem_inter] at nx ny
    clear * - p r s nx ny; tauto
  have n := cover_requires_five G T H sub vol cap ind; omega

private theorem independent_nine_budget_86 (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (I : Finset V) (nine : I.card=9)
    (ind : Independent G I) :
    let T := Iᶜ
    let J := I.filter (fun x => G.degree x=8)
    T.card=13 ∧ 5≤J.card ∧ (∑ x∈T,(mask G T x).card)=36 ∧
      ∀ x∈T, G.degree x=8 ∧ 4≤(mask G I x).card ∧ (mask G T x).card≤4 := by
  classical
  intro T J
  let δ (x : V) := 8-G.degree x
  have bal (U : Finset V) : (∑ x∈U,δ x)+(∑ x∈U,G.degree x)=U.card*8 := by
    have h := sum_congr (s₁:=U) rfl (fun x _ => show δ x+G.degree x=8 from Nat.sub_add_cancel (cap x))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have total := bal univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at total
  have loss := independent_identity G I ind
  have fail : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
  have split := sum_add_sum_compl I δ
  have local' := bal I
  rw [nine] at local'
  have tight : lossOn G univ (fun x => decide (x∈I))=36 := by omega
  have zeros : (∑ x∈T,δ x)=0 := by change (∑ x∈Iᶜ,δ x)=0; omega
  have off (x) (hx : x∈T) : G.degree x=8 := by
    have a := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) hx
    have b := cap x; change 8-G.degree x≤_ at a; omega
  have weak := sum_le_sum (s:=I\J) (fun x hx => show 1≤δ x by
    have ix := (mem_sdiff.mp hx).1
    have d : G.degree x≠8 := fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ix,e⟩)
    dsimp [δ]; have := cap x; omega)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_sdiff_of_subset (show J⊆I from filter_subset _ _),nine] at weak
  have lower := sum_le_sum_of_subset (f:=δ) (show I\J⊆I from sdiff_subset)
  have nJ : 5≤J.card := by omega
  have v := loss_by_sides G I; rw [independent_zero G I ind,tight,zero_add] at v
  refine ⟨by rw [show T=Iᶜ from rfl,card_compl,order,nine],nJ,v.symm,?_⟩
  intro x hx
  have d := off x hx
  have lo := tight_single G bad tight.le (mem_compl.mp hx)
  have e := mask_add G x I Iᶜ disjoint_compl_right
  rw [union_compl,show (mask G univ x).card=G.degree x by simp [mask],d] at e
  change G.degree x≤2*(mask G I x).card at lo
  change G.degree x=8 ∧ 4≤(mask G I x).card ∧ (mask G Iᶜ x).card≤4; omega

private theorem two_full_rows_cut (ht : G.CliqueFree 3) (mass : G.edgeFinset.card=86)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (I J A B T P R : Finset V)
    (nine : I.card=9) (ind : Independent G I) (tc : T=Iᶜ) (jI : J⊆I)
    (j5 : 5≤J.card) (split : A∪B=J) (dis : Disjoint A B) (larger : B.card≤A.card)
    (rowA : ∀ i∈A,G.neighborFinset i=P) (rowB : ∀ i∈B,G.neighborFinset i=R)
    (pt : P⊆T) (rt : R⊆T) (p8 : P.card=8) (r8 : R.card=8)
    (ip : Independent G P) (ir : Independent G R) (thirteen : T.card=13)
    (vol : (∑ x∈T,(mask G T x).card)=36)
    (rows : ∀ x∈T,G.degree x=8 ∧ 4≤(mask G I x).card ∧ (mask G T x).card≤4) : False := by
  classical
  let K := T\(P∪R)
  let L := I\J
  have counts : A.card+B.card=J.card := (card_union_of_disjoint dis).symm.trans (congrArg card split)
  have aI : A⊆I := (show A⊆J from split ▸ subset_union_left).trans jI
  have bI : B⊆I := (show B⊆J from split ▸ subset_union_right).trans jI
  have ll : L.card+J.card=9 := (card_sdiff_add_card_eq_card jI).trans nine
  have ut : P∪R⊆T := union_subset pt rt
  have complement : K.card+(P∪R).card=13 := (card_sdiff_add_card_eq_card ut).trans thirteen
  have symm {x y : V} (m : y∈G.neighborFinset x) : x∈G.neighborFinset y :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm
  have d8A (i) (hi : i∈A) : G.degree i=8 := by rw [← G.card_neighborFinset_eq_degree,rowA i hi,p8]
  have uncovered (w) (hw : w∈K) : J.card=5 ∧ (mask G I w)=L ∧ L.card=4 := by
    obtain ⟨wt,off⟩ := mem_sdiff.mp hw
    have incl : mask G I w⊆L := by
      intro i h
      refine mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun ji => ?_⟩
      have wi := symm (mem_inter.mp h).1
      rcases mem_union.mp (split.ge ji) with ai|bi
      · exact off (mem_union_left _ (rowA i ai ▸ wi))
      · exact off (mem_union_right _ (rowB i bi ▸ wi))
    have n := card_le_card incl; have m := (rows w wt).2.1
    exact ⟨by omega,eq_of_subset_of_card_le incl (by omega),by omega⟩
  by_cases empty : K=∅
  · have zero : K.card=0 := card_eq_zero.mpr empty
    have h := card_union_add_card_inter P R
    have cross : (P∩R).card=3 := by omega
    have sep : Disjoint R A := disjoint_left.mpr fun _ hx ha => mem_compl.mp (tc ▸ rt hx) (aI ha)
    have e := transfer G R A sep ir (fun x hx y hy => ind x (aI hx) y (aI hy))
    have m (i) (hi : i∈A) : (mask G R i).card=3 := by change (G.neighborFinset i∩R).card=3; rw [rowA i hi,cross]
    rw [sum_congr rfl (fun x hx => (rows x (rt hx)).1),sum_congr rfl d8A,sum_congr rfl m,
      sum_const,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,r8,mass] at e
    exact bad ⟨fun x => decide (x∈R∪A),by omega⟩
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨jcard,wrow,l4⟩ := uncovered w hw
  have wt := (mem_sdiff.mp hw).1
  have disL {y} (wy : G.Adj w y) : Disjoint (G.neighborFinset y) L := by
    apply Finset.disjoint_left.mpr
    intro z yz zl
    have zw := (mem_inter.mp (wrow.ge zl)).1
    exact neighbor_independent G ht z w y (symm zw) (symm yz) wy
  by_cases same : P=R
  · have ki : Independent G K := by
      obtain ⟨l,hl⟩ := card_pos.mp (show 0<L.card by omega)
      intro x hx y hy adj
      have nx := (mem_inter.mp ((uncovered x hx).2.1.ge hl)).1
      have ny := (mem_inter.mp ((uncovered y hy).2.1.ge hl)).1
      exact neighbor_independent G ht l x y (symm nx) (symm ny) adj
    have no (i) (hi : i∈J) (x) (hx : x∈K) : ¬G.Adj i x := by
      intro edge
      have m := (G.mem_neighborFinset _ _).mpr edge
      rcases mem_union.mp (split.ge hi) with ai|bi
      · exact (mem_sdiff.mp hx).2 (mem_union_left _ (rowA i ai ▸ m))
      · exact (mem_sdiff.mp hx).2 (mem_union_right _ (rowB i bi ▸ m))
    have good : Independent G (J∪K) := by
      intro x hx y hy
      rcases mem_union.mp hx with jx|kx <;> rcases mem_union.mp hy with jy|ky
      · exact ind x (jI jx) y (jI jy)
      · exact no x jx y ky
      · exact fun h => no y jy x kx h.symm
      · exact ki x kx y ky
    have jk : Disjoint J K := disjoint_left.mpr fun _ jx kx => mem_compl.mp (tc ▸ (mem_sdiff.mp kx).1) (jI jx)
    have deg8 (x) (hx : x∈J∪K) : G.degree x=8 := by
      rcases mem_union.mp hx with jx|kx
      · rcases mem_union.mp (split.ge jx) with ax|bx
        · exact d8A x ax
        · rw [← G.card_neighborFinset_eq_degree,rowB x bx,r8]
      · exact (rows x (mem_sdiff.mp kx).1).1
    have e := independent_identity G (J∪K) good
    rw [same,union_self,r8] at complement
    rw [sum_congr rfl deg8,sum_const,Nat.nsmul_eq_mul,card_union_of_disjoint jk,jcard,mass] at e
    exact bad ⟨fun x => decide (x∈J∪K),by omega⟩
  have k1 : K.card=1 := by
    have e := eight_set_complements G T P R thirteen vol (fun x hx => (rows x hx).2.2) pt rt p8 r8 ip ir same
    have eq : (T\P)∩(T\R)=K := by ext x; simp [K]; tauto
    rw [eq] at e; have pos := card_pos.mpr ⟨w,hw⟩; omega
  have singleton : K={w} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simp [k1])).symm
  have hits (y) (yt : y∈T) (wy : G.Adj w y) : y∈P\R := by
    have all : mask G I y⊆J := by
      intro i ih
      by_contra out
      exact disjoint_left.mp (disL wy) (mem_inter.mp ih).1 (mem_sdiff.mpr ⟨(mem_inter.mp ih).2,out⟩)
    have yp : y∈P := by
      by_contra off
      have sub : mask G I y⊆B := by
        intro i ih
        rcases mem_union.mp (split.ge (all ih)) with ai|bi
        · exact False.elim (off (rowA i ai ▸ symm (mem_inter.mp ih).1))
        · exact bi
      have n := card_le_card sub; have lo := (rows y yt).2.1; omega
    refine mem_sdiff.mpr ⟨yp,?_⟩
    intro yr
    have shy : mask G T y⊆K := by
      intro z hz
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
      exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h => (mem_union.mp h).elim (fun zp => ip y yp z zp adj) (fun zr => ir y yr z zr adj)⟩
    have high := card_le_card all; have low := card_le_card shy
    have e := mask_add G y I Iᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ y).card=G.degree y by simp [mask],(rows y yt).1,← tc] at e
    omega
  have cover : Independent G (T\(P\R)) := by
    intro x hx y hy xy
    have which (z) (hz : z∈T\(P\R)) : z∈R ∨ z=w := by
      by_cases zr : z∈R
      · exact Or.inl zr
      right
      have zk : z∈K := mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h => (mem_union.mp h).elim
        (fun zp => (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨zp,zr⟩)) zr⟩
      exact mem_singleton.mp (singleton ▸ zk)
    rcases which x hx with xr|rfl
    · rcases which y hy with yr|rfl
      · exact ir x xr y yr xy
      · exact (mem_sdiff.mp hx).2 (hits x (mem_sdiff.mp hx).1 xy.symm)
    · exact (mem_sdiff.mp hy).2 (hits y (mem_sdiff.mp hy).1 xy)
  have n := cover_requires_five G T (P\R) (sdiff_subset.trans pt) vol (fun x hx => (rows x hx).2.2) cover
  have un := card_union_add_card_inter P R
  have df := card_sdiff_add_card_inter P R
  omega

/-- For a triangle-free graph on 22 vertices with 86 edges and maximum
degree at most eight, any independent nine-set yields a cut losing at most
seventeen edges. No maximality or neighborhood-type hypothesis is needed. -/
theorem independent_nine_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    (I : Finset V) (nine : I.card=9) (ind : ∀ x∈I,∀ y∈I,¬G.Adj x y) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let T := Iᶜ
  let J := I.filter fun x => G.degree x=8
  let N (i : V) := G.neighborFinset i
  obtain ⟨thirteen,j5,vol,rows⟩ := independent_nine_budget_86 G order mass cap bad I nine ind
  change T.card=13 at thirteen; change 5≤J.card at j5
  have sub (i) (hi : i∈J) : N i⊆T := fun x hx => mem_compl.mpr fun m =>
    ind i (mem_filter.mp hi).1 x m ((G.mem_neighborFinset _ _).mp hx)
  have size (i) (hi : i∈J) : (N i).card=8 := (G.card_neighborFinset_eq_degree _).trans (mem_filter.mp hi).2
  have indep (i) : Independent G (N i) := fun x hx y hy => neighbor_independent G ht i x y hx hy
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<J.card by omega)
  have two : ∃ b∈J, ∀ i∈J,N i=N a ∨ N i=N b := by
    by_cases diff : ∃ b∈J,N b≠N a
    · obtain ⟨b,hb,ba⟩ := diff
      refine ⟨b,hb,?_⟩
      intro i hi
      have h := at_most_two_eight_sets G T thirteen vol (fun x hx => (rows x hx).2.2) (N i) (N a) (N b)
        (sub i hi) (sub a ha) (sub b hb) (size i hi) (size a ha) (size b hb)
        (indep i) (indep a) (indep b)
      exact h.elim Or.inl (fun p => Or.inr (p.resolve_right ba.symm))
    · push Not at diff
      exact ⟨a,ha,fun i hi => Or.inl (diff i hi)⟩
  obtain ⟨b,hb,hbAll⟩ := two
  let A := J.filter fun i => N i=N a
  let B := J\A
  have split : A∪B=J := union_sdiff_of_subset (filter_subset _ _)
  have di : Disjoint A B := disjoint_left.mpr fun _ am bm => (mem_sdiff.mp bm).2 am
  have ra (i) (hi : i∈A) : N i=N a := (mem_filter.mp hi).2
  have rb (i) (hi : i∈B) : N i=N b := (hbAll i (mem_sdiff.mp hi).1).resolve_left (fun e =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩))
  by_cases le : B.card≤A.card
  · exact two_full_rows_cut G ht mass bad I J A B T (N a) (N b) nine ind rfl (filter_subset _ _) j5 split di le ra rb
      (sub a ha) (sub b hb) (size a ha) (size b hb) (indep a) (indep b) thirteen vol rows
  · exact two_full_rows_cut G ht mass bad I J B A T (N b) (N a) nine ind rfl (filter_subset _ _) j5
      (by rwa [union_comm]) di.symm (by omega) rb ra (sub b hb) (sub a ha) (size b hb) (size a ha) (indep b) (indep a) thirteen vol rows

#print axioms independent_nine_cut_86

/-- Each quotient edge between twin pairs contributes four undirected edges. -/
private theorem paired_rectangle (X : Finset V)
    (pairs : ∀ S∈X.image (fun x => G.neighborFinset x),
      (X.filter (fun x => G.neighborFinset x=S)).card=2) : 8 ∣ rectangle G X X := by
  classical
  let N (x : V) := G.neighborFinset x
  let J := X.image N
  let F (S : Finset V) := X.filter fun x => N x=S
  let U (K : Finset (Finset V)) := K.biUnion F
  have each (s) (hs : s∈J) : (F s).card=2 := pairs s hs
  have joined (K : Finset (Finset V)) (sub : K⊆J) :
      (8 ∣ rectangle G (U K) (U K)) ∧ ∀ r, 2 ∣ (∑ y∈U K, arc G r y) := by
    induction K using Finset.induction_on with
    | empty => simp [U,rectangle]
    | @insert s K fresh ih =>
      have hs := sub (mem_insert_self _ _)
      obtain ⟨prev,even⟩ := ih (fun x hx => sub (mem_insert_of_mem hx))
      have split : U (insert s K)=F s∪U K := by simp [U]
      have sep : Disjoint (F s) (U K) := by
        apply Finset.disjoint_left.mpr
        intro x hx hu
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hu
        exact fresh (((mem_filter.mp xt).2.symm.trans (mem_filter.mp hx).2) ▸ ht)
      obtain ⟨r,hr⟩ := card_pos.mp (show 0<(F s).card by rw [each s hs]; decide)
      have same (x) (hx : x∈F s) (y) : arc G x y=arc G r y := by
        have eq : G.neighborFinset x=G.neighborFinset r := (mem_filter.mp hx).2.trans (mem_filter.mp hr).2.symm
        have iff : G.Adj x y ↔ G.Adj r y := by rw [← G.mem_neighborFinset,← G.mem_neighborFinset,eq]
        simp only [arc,if_congr iff rfl rfl]
      have no (x) (hx : x∈F s) (y) (hy : y∈F s) : arc G x y=0 := by
        have h := (same x hx y).trans (show arc G r y=arc G y y from by
          rw [show arc G r y=arc G y r by simp [arc,G.adj_comm r y],same y hy r]
          simp [arc])
        simpa [arc] using h
      have zero : rectangle G (F s) (F s)=0 := sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => no x hx y hy))
      have cross : rectangle G (F s) (U K)=2*(∑ y∈U K,arc G r y) := by
        unfold rectangle
        rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y _ => same x hx y)),sum_const,each s hs,Nat.nsmul_eq_mul]
      rw [split]
      constructor
      · rw [rectangle_union G _ _ _ sep,rectangle_symm G (F s) (F s ∪ U K),rectangle_union G _ _ _ sep,
          rectangle_symm G (U K) (F s ∪ U K),rectangle_union G _ _ _ sep,rectangle_symm G (U K) (F s),zero,cross]
        obtain ⟨m,hm⟩ := prev; obtain ⟨n,hn⟩ := even r; exact ⟨m+n,by omega⟩
      · intro w
        have incoming (y) (hy : y∈F s) : arc G w y=arc G r w := by
          rw [show arc G w y=arc G y w by simp [arc,G.adj_comm w y]]; exact same y hy w
        rw [sum_union sep,sum_congr rfl incoming,sum_const,each s hs,Nat.nsmul_eq_mul]
        exact dvd_add (dvd_mul_right _ _) (even w)
  have eq : U J=X := by
    ext x; simp only [U,mem_biUnion]
    exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,fun hx => ⟨N x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  exact eq ▸ (joined J Subset.rfl).1

private theorem identical_low_impossible_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ x,G.degree x≤8) (types : 14≤(univ.image (fun x => G.neighborFinset x)).card)
    (alpha : ∀ I : Finset V, Independent G I → I.card≤8)
    (L : Finset V) (l : V) (hl : l∈L) (D : Finset V)
    (common : ∀ x∈L,G.neighborFinset x=D) (lowD : D.card<8)
    (profile : (L.card=1 ∧ D.card=4) ∨ (L.card=2 ∧ D.card=6) ∨ (L.card=4 ∧ D.card=7))
    (others : ∀ x∉L,G.degree x=8) : False := by
  classical
  let N (x : V) := G.neighborFinset x
  let U := L ∪ D
  let X := Uᶜ
  let k := 8-L.card
  have low (x) (hx : x ∈ L) : G.degree x = D.card :=
    (G.card_neighborFinset_eq_degree x).symm.trans (congrArg Finset.card (common x hx))
  have ld : Disjoint L D := Finset.disjoint_left.mpr fun x hx xd => by
    have xx := (common x hx).symm ▸ xd
    exact (G.loopless.irrefl x) ((G.mem_neighborFinset _ _).mp xx)
  have off {x} (hx : x ∈ X) : x ∉ L := fun h => (mem_compl.mp hx) (mem_union_left _ h)
  have clean {x} (hx : x ∈ X) {j} (hj : j ∈ N x) : j ∉ L := by
    intro jl
    have m : x ∈ G.neighborFinset j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hj).symm
    exact (mem_compl.mp hx) (mem_union_right _ (common j jl ▸ m))
  have unionAll : X ∪ U = univ := by ext x; simp [X]; exact em' _
  have sep : Disjoint X U := disjoint_compl_left
  have us : U.card = L.card + D.card := card_union_of_disjoint ld
  have close {v x} (hv : v ∈ X) (e : N x=N v) : x ∈ X := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with xl|xd
    · have dEq := (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card e).trans (G.card_neighborFinset_eq_degree v))
      rw [low x xl,others v (off hv)] at dEq
      omega
    · have m : x ∈ G.neighborFinset l := (common l hl).symm ▸ xd
      have lx : l ∈ N x := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm
      exact clean hv (e ▸ lx) hl
  have twins (t) (hty : t ∈ X.image N) : 2 ≤ (X.filter (fun x => N x=t)).card := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hty
    have b := local_twin_class G ht (by decide : 0 < 8) cap alpha v (others v (off hv))
      (fun _ hj => others _ (clean hv hj))
    rw [order] at b
    have sub : univ.filter (fun x => N x = N v) ⊆ X.filter (fun x => N x = N v) := by
      intro x h
      exact mem_filter.mpr ⟨close hv (mem_filter.mp h).2,(mem_filter.mp h).2⟩
    have z := card_le_card sub
    change 3*8 ≤ 22 + (univ.filter (fun x => N x=N v)).card at b
    omega

  have xSize : X.card+L.card+D.card=22 := by
    have sz := card_le_univ U
    dsimp only [X]; rw [card_compl,order]; rw [order] at sz; omega
  have many : 14≤(X.image N).card+D.card+1 := by
    change 14≤(univ.image N).card at types
    rw [← unionAll,image_union] at types
    have h := card_union_le (X.image N) (U.image N)
    have sub : U.image N⊆insert D (D.image N) := by
      intro t tm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp tm
      rcases mem_union.mp hx with xl|xd
      · exact mem_insert.mpr (Or.inl (common x xl))
      · exact mem_insert_of_mem (mem_image_of_mem _ xd)
    have b := card_le_card sub
    have c := card_insert_le D (D.image N)
    have m := card_image_le (s:=D) (f:=N)
    omega
  let J := X.image N
  let f (S : Finset V) := (X.filter (fun x => N x=S)).card
  have total := sum_fiberwise_of_maps_to (s:=X) (t:=J) (g:=N) (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at total
  change (∑ S∈J,f S)=X.card at total
  have base (S) (hs : S∈J) : 2≤f S := twins S hs
  have min := sum_le_sum base
  rw [sum_const,Nat.nsmul_eq_mul,total] at min
  change 14≤J.card+D.card+1 at many
  obtain ⟨l2,d6⟩ : L.card=2 ∧ D.card=6 := by rcases profile with h|h|h <;> omega
  have pairs (S) (hs : S∈J) : f S=2 := by
    have tail := sum_le_sum (s:=J.erase S) (fun R hr => base R (mem_erase.mp hr).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hs] at tail
    have split := sum_erase_add (s:=J) f hs
    have b := base S hs; omega
  have eight := paired_rectangle G X pairs
  have rowD (x) (hx : x ∈ D) : ∑ y ∈ X, arc G x y = k := by
    have lx : x ∈ G.neighborFinset l := (common l hl).symm ▸ hx
    have sub : L ⊆ N x := by
      intro y yl
      have xy : x ∈ G.neighborFinset y := (common y yl).symm ▸ hx
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xy).symm
    have e : X.filter (G.Adj x) = N x \ L := by
      ext y
      simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨yx,xy⟩
        exact ⟨(G.mem_neighborFinset _ _).mpr xy,off yx⟩
      · rintro ⟨xy,yl⟩
        refine ⟨mem_compl.mpr (fun h => ?_),(G.mem_neighborFinset _ _).mp xy⟩
        rcases mem_union.mp h with a|yd
        · exact yl a
        · exact neighbor_independent G ht l x y lx ((common l hl).symm ▸ yd) ((G.mem_neighborFinset _ _).mp xy)
    have nx : (N x).card = 8 := (G.card_neighborFinset_eq_degree _).trans
      (others x (fun xl => Finset.disjoint_left.mp ld xl hx))
    simp only [arc,sum_boole,Nat.cast_id,e,card_sdiff_of_subset sub,nx,k]
  have rowLow (x) (hx : x ∈ L) : ∑ y ∈ X, arc G x y = 0 := by
    apply sum_eq_zero
    intro y hy
    have no : ¬ G.Adj x y := fun xy => clean hy ((G.mem_neighborFinset _ _).mpr xy.symm) hx
    simp [arc,no]

  have dx : rectangle G U X=36 := by
    rw [show U=L∪D from rfl,rectangle_union G _ _ _ ld]
    change (∑ x∈L,∑ y∈X,arc G x y)+(∑ x∈D,∑ y∈X,arc G x y)=36
    rw [sum_eq_zero rowLow,zero_add,sum_congr rfl rowD,sum_const,Nat.nsmul_eq_mul,d6,show k=6 by dsimp [k]; omega]
  have full : rectangle G univ X=X.card*8 := by
    rw [rectangle_symm]
    simp only [rectangle,arc_sum,sum_congr rfl (fun x hx => others x (off hx)),sum_const,Nat.nsmul_eq_mul]
  rw [← unionAll,rectangle_union G _ _ _ sep,dx] at full
  omega

/-- In the 86-edge, degree-eight stratum a graph resisting the target cut
has independence number eight and minimum degree at least five. At least
two of the deficient vertices have different open neighborhoods. -/
theorem cap_eight_frontier_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    G.indepNum=8 ∧ (∀ x,5≤G.degree x) ∧
      ∃ a b, G.degree a<8 ∧ G.degree b<8 ∧ G.neighborFinset a≠G.neighborFinset b := by
  classical
  have alpha (I : Finset V) (ind : Independent G I) : I.card≤8 := by
    by_contra! h
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G ht order mass cap J nine (fun x hx y hy => ind x (sub hx) y (sub hy)))
  let δ (x : V) := 8-G.degree x
  have h := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => show δ x+G.degree x=8 from Nat.sub_add_cancel (cap x))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at h
  have budget : ∑ x,δ x=4 := by omega
  have deficient : ∃ a b, G.degree a<8 ∧ G.degree b<8 ∧ G.neighborFinset a≠G.neighborFinset b := by
    by_contra! same
    let L := univ.filter (fun x => G.degree x<8)
    have others (x) (hx : x∉L) : G.degree x=8 := by
      have d := cap x
      have notlt : ¬G.degree x<8 := fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
      omega
    obtain ⟨l,hl⟩ : L.Nonempty := by
      by_contra empty
      have z : (∑ x,δ x)=0 := sum_eq_zero (fun x _ => by
        have off : x∉L := fun hx => empty ⟨x,hx⟩
        simp [δ,others x off])
      omega
    let D := G.neighborFinset l
    have low : D.card<8 := by change (G.neighborFinset l).card<8; rw [G.card_neighborFinset_eq_degree]; exact (mem_filter.mp hl).2
    have common (x) (hx : x∈L) : G.neighborFinset x=D := same x l (mem_filter.mp hx).2 (mem_filter.mp hl).2
    have eq (x) : δ x=if x∈L then 8-D.card else 0 := by
      by_cases xl : x∈L
      · have d := (G.card_neighborFinset_eq_degree x).symm.trans (congrArg card (common x xl))
        simp [δ,xl,d]
      · simp [δ,xl,others x xl]
    rw [sum_congr rfl (fun x _ => eq x)] at budget
    simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul] at budget
    have lc := card_pos.mpr ⟨l,hl⟩
    let g := 8-D.card
    change L.card*g=4 at budget
    have pos : 0<g := by dsimp [g]; omega
    have bound : g≤4 := by have k := Nat.mul_le_mul_right g (show 1≤L.card by omega); simpa [budget] using k
    have profile : (L.card=1 ∧ D.card=4) ∨ (L.card=2 ∧ D.card=6) ∨ (L.card=4 ∧ D.card=7) := by
      have rel : g+D.card=8 := Nat.sub_add_cancel low.le
      rcases (show g=1 ∨ g=2 ∨ g=3 ∨ g=4 by omega) with e|e|e|e <;> rw [e] at budget <;> omega
    exact identical_low_impossible_86 G ht order cap types alpha L l hl D common low profile others
  have minDeg (x : V) : 5≤G.degree x := by
    obtain ⟨a,b,da,db,ne⟩ := deficient
    have pick : ∃ y,y≠x ∧ G.degree y<8 := by
      by_cases ax : a=x
      · exact ⟨b,fun e => ne (congrArg (fun i => G.neighborFinset i) (ax.trans e.symm)),db⟩
      · exact ⟨a,ax,da⟩
    obtain ⟨y,ne,dy⟩ := pick
    have pair := sum_le_sum_of_subset (f:=δ) (subset_univ ({x,y}:Finset V))
    rw [sum_pair ne.symm,budget] at pair
    dsimp [δ] at pair; omega
  have high : ∃ x,G.degree x=8 := by
    by_contra! none
    have s := sum_le_sum (s:=(univ : Finset V)) (fun x _ => show G.degree x≤7 by have := cap x; have := none x; omega)
    rw [sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at s
    omega
  obtain ⟨x,dx⟩ := high
  have ind : G.IsIndepSet (G.neighborFinset x) :=
    fun _ hy _ hz _ => neighbor_independent G ht x _ _ hy hz
  have floor := ind.card_le_indepNum
  rw [G.card_neighborFinset_eq_degree,dx] at floor
  obtain ⟨I,hI⟩ := SimpleGraph.maximumIndepSet_exists (G:=G)
  have top := alpha I (fun u hu v hv edge => hI.isIndepSet hu hv edge.ne edge)
  rw [SimpleGraph.maximumIndepSet_card_eq_indepNum I hI] at top
  exact ⟨by omega,minDeg,deficient⟩

#print axioms cap_eight_frontier_86

/-- Remove one neighbor from an eight-vertex maximum neighborhood. If all
seven remaining vertices have maximum degree, a singleton neighborhood type
forces a second way of extending those seven. The replacement is adjacent to
the removed vertex, and the new neighborhood occurs at least twice. -/
theorem seven_neighbor_exchange (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (cap : ∀ v, G.degree v ≤ 8) (alpha : G.indepNum ≤ 8)
    {x l : V} (dx : G.degree x = 8) (lx : l ∈ G.neighborFinset x)
    (full : ∀ j ∈ (G.neighborFinset x).erase l, G.degree j = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x) :
    ∃ z, z ∉ G.neighborFinset x ∧ G.Adj l z ∧
      2 ≤ (univ.filter fun v => G.neighborFinset v =
        insert z ((G.neighborFinset x).erase l)).card := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A.erase l
  let B := Q.biUnion N
  let F := univ.filter fun v => ∀ j ∈ Q, v ∈ N j
  have sizeA : A.card = 8 := (G.card_neighborFinset_eq_degree x).trans dx
  have sizeQ : Q.card = 7 := by change (A.erase l).card = 7; rw [card_erase_of_mem lx,sizeA]
  have iq : Independent G Q := fun a ha b hb =>
    neighbor_independent G sat.prop x a b (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 :=
    (show G.IsIndepSet I from fun _ a _ b _ => hi _ a _ b).card_le_indepNum.trans alpha
  have hj := maximum_family G N Q 8
    (fun j h => (G.card_neighborFinset_eq_degree j).trans (full j h))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound
    (card_pos.mp (by omega))
  change 16 ≤ B.card + F.card at hj
  have subB : B ⊆ Aᶜ := by
    intro v m
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
    exact mem_compl.mpr fun h => neighbor_independent G sat.prop x j v (mem_of_mem_erase hj) h
      ((G.mem_neighborFinset _ _).mp hv)
  have avail : Aᶜ.card = 14 := by rw [card_compl,sizeA,order]
  have nb := card_le_card subB
  have complete {v} (hv : v ∈ F) : Q ⊆ N v := fun j h =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hv).2 j h)).symm
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have outside {v} (hv : v ∈ F) (vx : v ≠ x) :
      ∃ z, z ∉ A ∧ N v = insert z Q := by
    have no : ¬ N v ⊆ A := fun h => vx (unique v (equal_of_neighbor_subset G sat h))
    obtain ⟨z,zm,za⟩ := not_subset.mp no
    have zq : z ∉ Q := fun h => za (mem_of_mem_erase h)
    have zs : insert z Q ⊆ N v := insert_subset zm (complete hv)
    have eight : (insert z Q).card = 8 := by rw [card_insert_of_notMem zq,sizeQ]
    exact ⟨z,za,(eq_of_subset_of_card_le zs (by rw [eight]; exact (G.card_neighborFinset_eq_degree v).le.trans (cap v))).symm⟩
  obtain ⟨z,za,ey⟩ := outside hy yx
  have extension {v w} (hw : N v = insert w Q) : ∀ q ∈ Q, ¬ G.Adj w q := by
    intro q hq
    apply neighbor_independent G sat.prop v w q
    · change w ∈ N v; rw [hw]; exact mem_insert_self _ _
    · change q ∈ N v; rw [hw]; exact mem_insert_of_mem hq
  have join {a b : V} (aq : a ∉ Q) (bq : b ∉ Q) (ab : a ≠ b)
      (na : ∀ q ∈ Q, ¬ G.Adj a q) (nb' : ∀ q ∈ Q, ¬ G.Adj b q) : G.Adj a b := by
    by_contra no
    have ib : Independent G (insert a (insert b Q)) := by
      intro u hu v hv
      simp only [mem_insert] at hu hv
      rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
      · exact G.loopless.irrefl _
      · exact no
      · exact na _ hv
      · exact fun h => no h.symm
      · exact G.loopless.irrefl _
      · exact nb' _ hv
      · exact fun h => na _ hu h.symm
      · exact fun h => nb' _ hu h.symm
      · exact iq _ hu _ hv
    have count := bound _ ib
    rw [card_insert_of_notMem (show a ∉ insert b Q by simpa only [mem_insert,not_or] using And.intro ab aq),
      card_insert_of_notMem bq,sizeQ] at count
    omega
  have lq : l ∉ Q := notMem_erase _ _
  have zq : z ∉ Q := fun h => za (mem_of_mem_erase h)
  have ex : N x = insert l Q := (insert_erase lx).symm
  have lz := join lq zq (fun h => za (h ▸ lx)) (extension ex) (extension ey)
  have miss : z ∉ B := by
    intro h
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp h
    exact extension ey j hj ((G.mem_neighborFinset _ _).mp hz).symm
  have strict : B ⊂ Aᶜ := Finset.ssubset_iff_of_subset subB |>.mpr ⟨z,mem_compl.mpr za,miss⟩
  have shrunk := card_lt_card strict
  have forced {v} (hv : v ∈ F) (vx : v ≠ x) : N v = insert z Q := by
    obtain ⟨w,wa,ew⟩ := outside hv vx
    by_cases same : w = z
    · simpa only [same] using ew
    have wq : w ∉ Q := fun h => wa (mem_of_mem_erase h)
    have lw := join lq wq (fun h => wa (h ▸ lx)) (extension ex) (extension ew)
    have zw := join zq wq (Ne.symm same) (extension ey) (extension ew)
    exact False.elim (sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨lz,lw,zw⟩))
  have sub : F.erase x ⊆ univ.filter (fun v => N v = insert z Q) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,forced (mem_of_mem_erase hv) (ne_of_mem_erase hv)⟩
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hj : j ∈ A)).symm⟩
  have ct := card_le_card sub
  rw [card_erase_of_mem xF] at ct
  exact ⟨z,za,lz,by change 2 ≤ (univ.filter fun v => N v = insert z Q).card; omega⟩

#print axioms seven_neighbor_exchange

/-- For a singleton type with just one deficient neighbor l, the exchanged
vertex z shares only l with the root. The cut on the root neighborhood
together with z crosses 54 + deg(l) + deg(z) edges. -/
theorem exchange_obstruction_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86)
    (cap : ∀ v, G.degree v ≤ 8) {x l : V} (dx : G.degree x = 8)
    (lx : l ∈ G.neighborFinset x) (full : ∀ j ∈ (G.neighborFinset x).erase l, G.degree j = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    ∃ z, G.Adj l z ∧ G.neighborFinset z ∩ G.neighborFinset x = {l} ∧
      G.degree l + G.degree z ≤ 14 ∧
      2 ≤ (univ.filter fun v => G.neighborFinset v = insert z ((G.neighborFinset x).erase l)).card := by
  classical
  have alpha : G.indepNum ≤ 8 := by
    obtain ⟨I,hI⟩ := SimpleGraph.maximumIndepSet_exists (G:=G)
    by_contra! large
    have sz := SimpleGraph.maximumIndepSet_card_eq_indepNum I hI
    obtain ⟨J,ji,nine⟩ := exists_subset_card_eq (show 9 ≤ I.card by omega)
    exact bad (independent_nine_cut_86 G sat.prop order mass cap J nine
      (fun a ha b hb ab => hI.isIndepSet (ji ha) (ji hb) ab.ne ab))
  obtain ⟨z,za,lz,many⟩ := seven_neighbor_exchange G sat order cap alpha dx lx full unique
  let A := G.neighborFinset x
  let Q := A.erase l
  let P := univ.filter fun v => G.neighborFinset v = insert z Q
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < P.card by change 2 ≤ P.card at many; omega)
  have ey : G.neighborFinset y = insert z Q := (mem_filter.mp hy).2
  have zy : z ∈ G.neighborFinset y := ey ▸ mem_insert_self _ _
  have common : G.neighborFinset z ∩ A = {l} := by
    apply Subset.antisymm
    · intro q h
      by_contra no
      have ql : q ≠ l := fun eq => no (mem_singleton.mpr eq)
      have qy : q ∈ G.neighborFinset y := ey ▸ mem_insert_of_mem (mem_erase.mpr ⟨ql,(mem_inter.mp h).2⟩)
      exact neighbor_independent G sat.prop y z q zy qy ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr lz.symm,lx⟩)
  have cut := transfer G A {z} (Finset.disjoint_left.mpr (fun _ h k => za (mem_singleton.mp k ▸ h)))
    (fun a ha b hb => neighbor_independent G sat.prop x a b ha hb)
    (fun a ha b hb => by simpa only [mem_singleton.mp ha,mem_singleton.mp hb] using G.loopless.irrefl z)
  have maskOne : (mask G A z).card = 1 := by change (G.neighborFinset z ∩ A).card = 1; rw [common,card_singleton]
  have degSum := sum_erase_add A (fun v => G.degree v) lx
  have seven : Q.card = 7 := by
    change (A.erase l).card = 7; rw [card_erase_of_mem lx,G.card_neighborFinset_eq_degree,dx]
  have row : (∑ j ∈ A.erase l, G.degree j) = 56 := by
    rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul]; change Q.card * 8 = 56; rw [seven]
  rw [row] at degSum
  rw [sum_singleton,sum_singleton,maskOne,mass,← degSum] at cut
  have gap : 34 < lossOn G univ (fun v => decide (v ∈ A ∪ {z})) :=
    Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  exact ⟨z,lz,common,by omega,many⟩

#print axioms exchange_obstruction_86

/-- If the exceptional neighbor has degree seven and all its neighbors have
degree eight, the exchange already gives the desired cut. -/
theorem singleton_seven_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86)
    (cap : ∀ v, G.degree v ≤ 8) {x l : V} (dx : G.degree x = 8)
    (lx : l ∈ G.neighborFinset x) (dl : G.degree l = 7)
    (full : ∀ j ∈ (G.neighborFinset x).erase l, G.degree j = 8)
    (around : ∀ z ∈ G.neighborFinset l, G.degree z = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  obtain ⟨z,lz,_,small,_⟩ := exchange_obstruction_86 G sat order mass cap dx lx full unique bad
  rw [dl,around z ((G.mem_neighborFinset _ _).mpr lz)] at small
  omega

#print axioms singleton_seven_cut_86

/-- Four units of degree deficit and fourteen neighborhood types force
at least two singleton types of degree eight. With fewer deficient
vertices the lower bound increases one for one. -/
theorem high_singleton_count_86 (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86)
    (cap : ∀ v, G.degree v ≤ 8) (types : 14 ≤ (univ.image (fun v => G.neighborFinset v)).card) :
    let L := univ.filter fun v => G.degree v < 8
    let S := univ.filter fun x => G.degree x = 8 ∧ ∀ v, G.neighborFinset v = G.neighborFinset x → v = x
    6 ≤ L.card + S.card ∧ 2 ≤ S.card := by
  classical
  intro L S
  let N (v : V) := G.neighborFinset v
  let J := univ.image N
  let f (t : Finset V) := (univ.filter fun v => N v = t).card
  let T := J.filter fun t => f t = 1
  let δ (v : V) := 8 - G.degree v
  have deficit := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => show δ v + G.degree v = 8 from Nat.sub_add_cancel (cap v))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at deficit
  have small := sum_le_sum (s:=L) (fun v hv => show 1 ≤ δ v by
    have low : G.degree v < 8 := (mem_filter.mp hv).2
    dsimp [δ]; omega)
  have global := sum_le_sum_of_subset (f:=δ) (subset_univ L)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at small
  have total := sum_fiberwise_of_maps_to (s:=univ) (t:=J) (g:=N)
    (fun v hv => mem_image_of_mem _ hv) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_univ,order] at total
  change (∑ t∈J,f t) = 22 at total
  have subT : T ⊆ J := filter_subset _ _
  have one : (∑ t∈T,f t) = T.card := by
    rw [sum_congr rfl (fun t (ht : t∈T) => show f t=1 from (mem_filter.mp ht).2)]
    simp
  have rest := sum_le_sum (s:=J \ T) (fun t ht => show 2 ≤ f t by
    have jt := (mem_sdiff.mp ht).1
    obtain ⟨v,_,ev⟩ := mem_image.mp jt
    have pos := card_pos.mpr (show (univ.filter fun w => N w=t).Nonempty from
      ⟨v,mem_filter.mpr ⟨mem_univ _,ev⟩⟩)
    change 0 < f t at pos
    have ne : f t ≠ 1 := fun e => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨jt,e⟩)
    omega)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset subT] at rest
  have partition := sum_sdiff subT (f:=f)
  rw [one,total] at partition
  have supported : T ⊆ (L∪S).image N := by
    intro t ht
    obtain ⟨v,_,ev⟩ := mem_image.mp (subT ht)
    have oneFiber : (univ.filter fun w => N w=t).card = 1 := (mem_filter.mp ht).2
    obtain ⟨a,ea⟩ := card_eq_one.mp oneFiber
    have only (w) (hw : N w=t) : w=a := by
      apply mem_singleton.mp
      rw [← ea]
      exact mem_filter.mpr ⟨mem_univ _,hw⟩
    apply mem_image.mpr
    refine ⟨v,?_,ev⟩
    by_cases low : G.degree v < 8
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,low⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,le_antisymm (cap v) (Nat.le_of_not_gt low),
        fun w e => (only w (e.trans ev)).trans (only v ev).symm⟩)
  have limit := (card_le_card supported).trans ((card_image_le (s:=L∪S) (f:=N)).trans (card_union_le L S))
  change 14 ≤ J.card at types
  constructor <;> omega

#print axioms high_singleton_count_86

/-- If all deficient vertices have degree seven and are independent, any
obstruction has at least two degree-eight vertices with unique open
neighborhoods, each touching at least two deficient vertices. -/
theorem independent_sevens_obstruction_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86)
    (cap : ∀ v, G.degree v ≤ 8) (types : 14 ≤ (univ.image (fun v => G.neighborFinset v)).card)
    (seven : ∀ l, G.degree l < 8 → G.degree l = 7)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let L := univ.filter fun v => G.degree v < 8
    2 ≤ (univ.filter fun x => G.degree x = 8 ∧
      (∀ v, G.neighborFinset v = G.neighborFinset x → v = x) ∧ 2 ≤ (G.neighborFinset x ∩ L).card).card := by
  classical
  intro L
  let S := univ.filter fun x => G.degree x = 8 ∧ ∀ v, G.neighborFinset v = G.neighborFinset x → v = x
  have count : 2 ≤ S.card := (high_singleton_count_86 G order mass cap types).2
  apply count.trans
  apply card_le_card
  intro x hx
  obtain ⟨dx,unique⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,dx,unique,?_⟩
  let A := G.neighborFinset x
  by_contra! few
  have eight {v} (off : v ∉ L) : G.degree v = 8 := le_antisymm (cap v)
    (Nat.le_of_not_gt fun low => off (mem_filter.mpr ⟨mem_univ _,low⟩))
  by_cases present : (A ∩ L).Nonempty
  · have positive := card_pos.mpr present
    have one : (A ∩ L).card = 1 := by change (A∩L).card < 2 at few; omega
    obtain ⟨l,single⟩ := card_eq_one.mp one
    have m : l ∈ A ∩ L := single ▸ mem_singleton_self _
    obtain ⟨lx,low⟩ := mem_inter.mp m
    have dl : G.degree l < 8 := (mem_filter.mp low).2
    apply bad (singleton_seven_cut_86 G sat order mass cap dx lx (seven l dl) ?_ ?_ unique)
    · intro j hj
      apply eight
      intro jl
      exact (ne_of_mem_erase hj) (mem_singleton.mp (single ▸ mem_inter.mpr ⟨mem_of_mem_erase hj,jl⟩))
    · intro z hz
      exact eight (fun zl => separate l z dl (mem_filter.mp zl).2 ((G.mem_neighborFinset _ _).mp hz))
  · have alpha := (cap_eight_frontier_86 G sat.prop order mass cap types bad).1
    have twins := local_twin_class G sat.prop (by decide : 0 < 8) cap
      (fun I hi => (show G.IsIndepSet I from fun _ ha _ hb _ => hi _ ha _ hb).card_le_indepNum.trans_eq alpha)
      x dx (fun v hv => eight (fun lv => present ⟨v,mem_inter.mpr ⟨hv,lv⟩⟩))
    have only : univ.filter (fun v => G.neighborFinset v=G.neighborFinset x) ⊆ {x} := fun v hv =>
      mem_singleton.mpr (unique v (mem_filter.mp hv).2)
    have h := card_le_card only
    rw [card_singleton] at h
    rw [order] at twins
    omega

#print axioms independent_sevens_obstruction_86

/-- Two outside vertices of degree eight whose neighbors on an independent
side are confined to the same pair can both be moved. If they are adjacent,
their neighborhoods on the side are disjoint. In either case the enlarged
side gains at least eight crossing edges. -/
theorem two_vertices_cut_86 (ht : G.CliqueFree 3) (mass : G.edgeFinset.card = 86)
    (A P : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (weight : 62 ≤ ∑ a ∈ A, G.degree a) (small : P.card ≤ 2)
    {z w : V} (ne : z ≠ w) (za : z ∉ A) (wa : w ∉ A)
    (dz : G.degree z = 8) (dw : G.degree w = 8)
    (zm : G.neighborFinset z ∩ A ⊆ P) (wm : G.neighborFinset w ∩ A ⊆ P) :
    ∃ c : V → Bool, lossOn G univ c ≤ 32 := by
  classical
  have start := independent_identity G A ind
  have single (t : V) : Independent G {t} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have zd : Disjoint A {z} := disjoint_left.mpr fun a ha hz => za (mem_singleton.mp hz ▸ ha)
  have wd : Disjoint (A∪{z}) {w} := by
    apply Finset.disjoint_left.mpr
    rintro a ha hw
    rw [mem_singleton.mp hw] at ha
    rcases mem_union.mp ha with h|h
    · exact wa h
    · exact ne (mem_singleton.mp h).symm
  have first := shift_into G A {z} zd (single z)
  have second := shift_into G (A∪{z}) {w} wd (single w)
  simp only [sum_singleton,dz,dw,mask_add G w A {z} zd] at first second
  rw [mass] at start
  have cost : (mask G A z).card + (mask G A w).card + (mask G {z} w).card ≤ 4 := by
    by_cases edge : G.Adj z w
    · have dis := mask_disjoint G ht A edge
      have joint := card_le_card (union_subset zm wm)
      change (mask G A z ∪ mask G A w).card ≤ P.card at joint
      rw [card_union_of_disjoint dis] at joint
      have one := card_le_card (show mask G {z} w ⊆ {z} from inter_subset_right)
      rw [card_singleton] at one; omega
    · have e : mask G {z} w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have aw := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
        rw [mem_singleton.mp (mem_inter.mp ha).2] at aw
        exact edge aw.symm
      rw [e,card_empty]
      have sz : (mask G A z).card ≤ P.card := card_le_card zm
      have sw : (mask G A w).card ≤ P.card := card_le_card wm
      omega
  exact ⟨fun v => decide (v ∈ (A ∪ {z}) ∪ {w}),by omega⟩

#print axioms two_vertices_cut_86

/-- Suppose a singleton root has six degree-eight neighbors and two
degree-seven neighbors. When the deficient vertices are independent, a
failed cut forces exactly one vertex outside the root neighborhood to
avoid all six full-degree neighbors. -/
theorem six_neighbor_unique_extension_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) (G.neighborFinset x \ P)).card = 1 := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun y => ∀ j ∈ Q, y ∈ N j
  change E.card = 1
  have siz : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have six : Q.card = 6 := by change (A\P).card = 6; rw [card_sdiff_of_subset inside,siz,two]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G sat.prop order mass cap J nine (fun a ha b hb => hi a (sub ha) b (sub hb)))
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound (card_pos.mp (by omega))
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro v m
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
    exact mem_compl.mpr fun h => ia j (mem_sdiff.mp hj).1 v h ((G.mem_neighborFinset _ _).mp hv)
  have hB := card_le_card subB
  rw [card_compl,siz,order] at hB
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have no : ¬N y ⊆ A := fun h => yx (unique y (equal_of_neighbor_subset G sat h))
  obtain ⟨z,zy,za⟩ := not_subset.mp no
  have ez : z ∈ E := by
    refine mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr ?_⟩
    intro j jz jq
    have jy := ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hy).2 j jq)).symm
    exact neighbor_independent G sat.prop y z j zy ((G.mem_neighborFinset _ _).mpr jy) ((G.mem_neighborFinset _ _).mp jz)
  have pos := card_pos.mpr (show E.Nonempty from ⟨z,ez⟩)
  have weight : (∑ j ∈ A, G.degree j) = 62 := by
    have split := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
    simp only [sum_const,Nat.nsmul_eq_mul,two] at split
    change Q.card * 8 + 2 * 7 = ∑ j ∈ A, G.degree j at split
    omega
  have maskSub (w) (hw : w ∈ E) : N w ∩ A ⊆ P := by
    intro j hj
    by_contra jp
    exact Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_inter.mp hj).1
      (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,jp⟩)
  have outside (w) (hw : w ∈ E) : w ∉ A := mem_compl.mp (mem_filter.mp hw).1
  have high (w) (hw : w ∈ E) : G.degree w = 8 := by
    have hcap := cap w
    by_contra diff
    have deficient : G.degree w < 8 := by omega
    have anti (j) (hj : j ∈ A) : ¬G.Adj w j := by
      intro e
      have jp := maskSub w hw (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hj⟩)
      exact separate w j deficient (by rw [low j jp]; decide) e
    have extended : Independent G (insert w A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact anti _ hb
      · exact fun e => anti _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ extended
    rw [card_insert_of_notMem (outside w hw),siz] at h
    omega
  by_contra different
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < E.card by omega)
  obtain ⟨c,hc⟩ := two_vertices_cut_86 G sat.prop mass A P ia weight.ge two.le ab
    (outside a ha) (outside b hb) (high a ha) (high b hb) (maskSub a ha) (maskSub b hb)
  exact bad ⟨c,hc.trans (by decide)⟩

#print axioms six_neighbor_unique_extension_86

/-- With six full-degree neighbors Q and two deficient neighbors P, every
alternative vertex adjacent to all of Q has the same open neighborhood.
It sees Q, the unique outside extension z, and exactly the members of P
not adjacent to z. There are at least two such alternative vertices. -/
theorem six_neighbor_exchange_class_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    let Q := A \ P
    ∃ z ∉ A, G.degree z = 8 ∧ (G.neighborFinset z ∩ P).Nonempty ∧
      Disjoint (G.neighborFinset z) Q ∧
      let T := insert z (A \ G.neighborFinset z)
      (∀ y, Q ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y = T) ∧
      2 ≤ (univ.filter fun y => G.neighborFinset y = T).card := by
  classical
  intro A Q
  let N (v : V) := G.neighborFinset v
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun v => ∀ j ∈ Q, v ∈ N j
  have one : E.card = 1 := six_neighbor_unique_extension_86 G sat order mass cap separate dx unique P inside two low full bad
  obtain ⟨z,ez⟩ := card_eq_one.mp one
  have zm : z ∈ E := ez ▸ mem_singleton_self _
  have za : z ∉ A := mem_compl.mp (mem_filter.mp zm).1
  have dis : Disjoint (N z) Q := (mem_filter.mp zm).2
  have size : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have six : Q.card = 6 := by change (A\P).card=6; rw [card_sdiff_of_subset inside,size,two]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G sat.prop order mass cap J nine (fun a ha b hb => hi a (sub ha) b (sub hb)))
  have pz : (N z ∩ P).Nonempty := by
    by_contra no
    have ni (j) (ja : j ∈ A) : ¬ G.Adj z j := by
      intro e
      have zj := (G.mem_neighborFinset _ _).mpr e
      by_cases jp : j ∈ P
      · exact no ⟨j,mem_inter.mpr ⟨zj,jp⟩⟩
      · exact Finset.disjoint_left.mp dis zj (mem_sdiff.mpr ⟨ja,jp⟩)
    have ind : Independent G (insert z A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact ni _ hb
      · exact fun e => ni _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ ind
    rw [card_insert_of_notMem za,size] at h
    omega
  have deg : G.degree z = 8 := by
    obtain ⟨p,hp⟩ := pz
    obtain ⟨zp,pl⟩ := mem_inter.mp hp
    have edge := (G.mem_neighborFinset _ _).mp zp
    have d := cap z
    by_contra ne
    exact separate z p (by omega) (by rw [low p pl]; decide) edge
  refine ⟨z,za,deg,pz,dis,?_⟩
  intro T
  have qT : Q ⊆ T := fun j h => mem_insert_of_mem (mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,fun nz => Finset.disjoint_left.mp dis nz h⟩)
  have it : Independent G T := by
    intro a ha b hb
    rcases mem_insert.mp ha with az|aa <;> rcases mem_insert.mp hb with bz|bb
    · subst a; subst b; exact G.loopless.irrefl _
    · subst a; exact fun e => (mem_sdiff.mp bb).2 ((G.mem_neighborFinset _ _).mpr e)
    · subst b; exact fun e => (mem_sdiff.mp aa).2 ((G.mem_neighborFinset _ _).mpr e.symm)
    · exact ia _ (mem_sdiff.mp aa).1 _ (mem_sdiff.mp bb).1
  have qn : Q.Nonempty := card_pos.mp (by omega)
  have forced (y) (qy : Q ⊆ N y) (ne : y ≠ x) : N y = T := by
    have out {w} (wy : w ∈ N y) (wa : w ∉ A) : w = z := by
      apply mem_singleton.mp
      rw [← ez]
      refine mem_filter.mpr ⟨mem_compl.mpr wa,Finset.disjoint_left.mpr ?_⟩
      intro j jn jq
      exact neighbor_independent G sat.prop y w j wy (qy jq) ((G.mem_neighborFinset _ _).mp jn)
    obtain ⟨w,wy,wa⟩ := not_subset.mp (show ¬ N y ⊆ A from fun h => ne (unique y (equal_of_neighbor_subset G sat h)))
    have zy : z ∈ N y := out wy wa ▸ wy
    apply complete_to_independent G sat it
    · obtain ⟨j,hj⟩ := qn
      exact fun yt => it _ yt _ (qT hj) ((G.mem_neighborFinset _ _).mp (qy hj))
    · intro t ty
      by_cases ta : t ∈ A
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ta,fun h =>
          neighbor_independent G sat.prop y z t zy ty ((G.mem_neighborFinset _ _).mp h)⟩)
      · exact mem_insert.mpr (Or.inl (out ty ta))
  refine ⟨forced,?_⟩
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound qn
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro t bt
    obtain ⟨j,jq,tj⟩ := mem_biUnion.mp bt
    exact mem_compl.mpr fun at' => ia j (mem_sdiff.mp jq).1 t at' ((G.mem_neighborFinset _ _).mp tj)
  have outside : z ∉ B := by
    intro bz
    obtain ⟨j,jq,zj⟩ := mem_biUnion.mp bz
    exact Finset.disjoint_left.mp dis ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp zj).symm) jq
  have strict := card_lt_card ((Finset.ssubset_iff_of_subset subB).mpr ⟨z,mem_compl.mpr za,outside⟩)
  rw [card_compl,size,order] at strict
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1).symm⟩
  have sub : F.erase x ⊆ univ.filter fun v => N v = T := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,forced v (fun j jq => ?_) (ne_of_mem_erase hv)⟩
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (mem_of_mem_erase hv)).2 j jq)).symm
  have h := card_le_card sub
  rw [card_erase_of_mem xF] at h
  change 2 ≤ (univ.filter fun v => N v = T).card
  omega

#print axioms six_neighbor_exchange_class_86

/-- Two degree-seven common neighbors of x and z, together with two
degree-seven twins on the opposite side of the exchange, suffice for the
target cut. All four units of degree deficit are already accounted for. -/
theorem double_attachment_cut_86 (tri : G.CliqueFree 3) (order : Fintype.card V = 22)
    (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x z : V} (dx : G.degree x=8) (dz : G.degree z=8) (xz : x ≠ z) (za : z ∉ G.neighborFinset x)
    (P : Finset V) (common : G.neighborFinset x ∩ G.neighborFinset z = P) (two : P.card=2)
    (low : ∀ p ∈ P, G.degree p=7)
    (twins : 2 ≤ (univ.filter fun v => G.neighborFinset v = insert z (G.neighborFinset x \ P)).card) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Z := N z
  let Q := A \ P
  let U := (A ∪ Z)ᶜ \ {x,z}
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have sizeA : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have sizeZ : Z.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have inA : P⊆A := common ▸ inter_subset_left
  have inZ : P⊆Z := common ▸ inter_subset_right
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inA,sizeA,two]
  have sz : x ∉ Z := fun h => za (sym h)
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have pair : ({x,z} : Finset V) ⊆ (A ∪ Z)ᶜ := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim (loop _) sz
    · exact mem_compl.mpr fun m => (mem_union.mp m).elim za (loop _)
  have sizeU : U.card=6 := by
    have count := card_union_add_card_inter A Z
    change A∩Z=P at common
    rw [common,two,sizeA,sizeZ] at count
    change ((A∪Z)ᶜ \ {x,z}).card=6
    rw [card_sdiff_of_subset pair,card_compl,order,card_pair xz]
    omega
  have um (v) : v ∈ U ↔ (v ∉ A ∧ v ∉ Z) ∧ (v ≠ x ∧ v ≠ z) := by
    simp [U,not_or]
  let H := univ.filter fun v => N v = insert z Q
  obtain ⟨Y,subY,sy⟩ := exists_subset_card_eq (show 2 ≤ H.card from twins)
  have ny {v} (vy : v ∈ Y) : N v=insert z Q := (mem_filter.mp (subY vy)).2
  have dy {v} (vy : v ∈ Y) : G.degree v = 7 := by
    rw [← G.card_neighborFinset_eq_degree]
    change (N v).card=7
    rw [ny vy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1),six]
  have yz {v} (vy : v ∈ Y) : v ∈ Z := sym ((ny vy).symm ▸ mem_insert_self _ _)
  have dyA : Disjoint Y A := by
    apply Finset.disjoint_left.mpr
    intro v vy va
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    have qv : q ∈ N v := (ny vy).symm ▸ mem_insert_of_mem hq
    exact neighbor_independent G tri x v q va (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qv)
  let D := P ∪ Y
  have pd : Disjoint P Y := (dyA.mono_right inA).symm
  have sizeD : D.card=4 := by change (P∪Y).card=4; rw [card_union_of_disjoint pd,two,sy]
  have dlow (v) (m : v ∈ D) : G.degree v=7 := (mem_union.mp m).elim (low v) dy
  let δ (v : V) := 8-G.degree v
  have total := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => show δ v+G.degree v=8 from Nat.sub_add_cancel (cap v))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at total
  have exhausted : (∑ v∈D,δ v)=4 := by
    rw [sum_congr rfl (fun v hv => show δ v=1 by dsimp [δ]; rw [dlow v hv]),sum_const,Nat.nsmul_eq_mul,sizeD]
  have high {v} (h : v ∉ D) : G.degree v=8 := by
    have lim := sum_le_sum_of_subset (f:=δ) (subset_univ (insert v D))
    rw [sum_insert h,exhausted] at lim
    have budget : (∑ j, δ j)=4 := by omega
    rw [budget] at lim
    dsimp [δ] at lim; have := cap v; omega
  have near {p} (pm : p ∈ P) : N p ⊆ insert x (insert z U) := by
    intro v vp
    by_cases vx : v=x
    · exact mem_insert.mpr (Or.inl vx)
    by_cases vz : v=z
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl vz))
    exact mem_insert_of_mem (mem_insert_of_mem ((um _).mpr
      ⟨⟨fun va => neighbor_independent G tri x p v (inA pm) va ((G.mem_neighborFinset _ _).mp vp),
        fun vz' => neighbor_independent G tri z p v (inZ pm) vz' ((G.mem_neighborFinset _ _).mp vp)⟩,vx,vz⟩))
  have miss (p) (pm : p ∈ P) : (U \ N p).card=1 := by
    have add : (N p \ U) = {x,z} := by
      ext v
      constructor
      · intro h
        rcases mem_insert.mp (near pm (mem_sdiff.mp h).1) with v1|h1
        · exact mem_insert.mpr (Or.inl v1)
        rcases mem_insert.mp h1 with v2|h2
        · exact mem_insert_of_mem (mem_singleton.mpr v2)
        · exact False.elim ((mem_sdiff.mp h).2 h2)
      · intro h
        rcases mem_insert.mp h with vx|vz
        · subst v; exact mem_sdiff.mpr ⟨sym (inA pm),fun hu => ((um _).mp hu).2.1 rfl⟩
        · have eq := mem_singleton.mp vz; subst v
          exact mem_sdiff.mpr ⟨sym (inZ pm),fun hu => ((um _).mp hu).2.2 rfl⟩
    have c := card_sdiff_add_card_inter (N p) U
    have d := card_sdiff_add_card_inter U (N p)
    rw [add,card_pair xz,inter_comm] at c
    change _ = (G.neighborFinset p).card at c
    rw [G.card_neighborFinset_eq_degree,low p pm] at c
    omega
  have highU {v} (vu : v ∈ U) : G.degree v=8 := high (fun vd =>
    (mem_union.mp vd).elim (fun vp => ((um _).mp vu).1.1 (inA vp)) (fun vy => ((um _).mp vu).1.2 (yz vy)))
  have alpha (I : Finset V) (hi : Independent G I) : I.card ≤ 8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9 ≤ I.card by omega)
    exact bad (independent_nine_cut_86 G tri order mass cap J nine (fun a ha b hb => hi a (sub ha) b (sub hb)))
  have sees (v) (vu : v ∈ U) : ∃ p ∈ P, v ∈ N p := by
    by_contra! none
    have clean (j) (jv : j ∈ N v) : G.degree j=8 := by
      apply high
      intro jd
      rcases mem_union.mp jd with jp|jy
      · exact none j jp (sym jv)
      · have m := sym jv
        rw [ny jy] at m
        exact (mem_insert.mp m).elim ((um _).mp vu).2.2 (fun q => ((um _).mp vu).1.1 (mem_sdiff.mp q).1)
    have many := local_twin_class G tri (by decide : 0<8) cap alpha v (highU vu) clean
    obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
    have sub : univ.filter (fun y => N y=N v) ⊆ U\N p := by
      intro y h
      have eq := (mem_filter.mp h).2
      have copy (j) : y ∈ N j ↔ v ∈ N j := ⟨fun m => sym (eq ▸ sym m),fun m => sym (eq.symm ▸ sym m)⟩
      have out : y ∉ N p := fun m => none p pm ((copy p).mp m)
      exact mem_sdiff.mpr ⟨(um _).mpr ⟨⟨fun m => ((um _).mp vu).1.1 ((copy x).mp m),
        fun m => ((um _).mp vu).1.2 ((copy z).mp m)⟩,
        fun e => out (e ▸ sym (inA pm)),fun e => out (e ▸ sym (inZ pm))⟩,out⟩
    have c := card_le_card sub
    rw [miss p pm] at c
    change 3*8 ≤ Fintype.card V + (univ.filter (fun y => N y=N v)).card at many
    rw [order] at many; omega
  obtain ⟨a,ap⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨r,er⟩ := card_eq_one.mp (miss a ap)
  have m : r ∈ U \ N a := er ▸ mem_singleton_self _
  obtain ⟨ru,ra⟩ := mem_sdiff.mp m
  obtain ⟨b,bp,rb⟩ := sees r ru
  have limited : mask G (N a) r ⊆ U \ N b := by
    intro j hj
    obtain ⟨jr,ja⟩ := mem_inter.mp hj
    have nox : j ≠ x := fun e => ((um _).mp ru).1.1 (sym (e ▸ jr))
    have noz : j ≠ z := fun e => ((um _).mp ru).1.2 (sym (e ▸ jr))
    have ju : j ∈ U := by
      rcases mem_insert.mp (near ap ja) with jx|j1
      · exact False.elim (nox jx)
      rcases mem_insert.mp j1 with jz|u
      · exact False.elim (noz jz)
      · exact u
    exact mem_sdiff.mpr ⟨ju,fun jb => neighbor_independent G tri b r j rb jb ((G.mem_neighborFinset _ _).mp jr)⟩
  have rc := card_le_card limited
  rw [miss b bp] at rc
  have ycost (y) (hy : y ∈ Y) : (mask G (N a) y).card ≤ 1 := by
    have sub : mask G (N a) y ⊆ {z} := by
      intro j hj
      obtain ⟨jy,ja⟩ := mem_inter.mp hj
      change j ∈ N y at jy
      rw [ny hy] at jy
      rcases mem_insert.mp jy with jz|jq
      · exact mem_singleton.mpr jz
      · exact False.elim (neighbor_independent G tri x a j (inA ap) (mem_sdiff.mp jq).1 ((G.mem_neighborFinset _ _).mp ja))
    exact (card_le_card sub).trans_eq (card_singleton _)
  have ry : r ∉ Y := fun h => ((um _).mp ru).1.2 (yz h)
  have yout {y} (hy : y∈Y) : y ∉ N a := fun h =>
    separate a y (by rw [low a ap]; decide) (by rw [dy hy]; decide) ((G.mem_neighborFinset _ _).mp h)
  have iy : Independent G (insert r Y) := by
    have anti (y) (hy : y ∈ Y) : ¬G.Adj y r := by
      intro e
      have m : r ∈ N y := (G.mem_neighborFinset _ _).mpr e
      rw [ny hy] at m
      exact (mem_insert.mp m).elim ((um _).mp ru).2.2 (fun q => ((um _).mp ru).1.1 (mem_sdiff.mp q).1)
    intro i hi j hj
    simp only [mem_insert] at hi hj
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · exact G.loopless.irrefl _
    · exact fun e => anti _ hj e.symm
    · exact anti _ hi
    · exact neighbor_independent G tri z i j (yz hi) (yz hj)
  have sep : Disjoint (N a) (insert r Y) := Finset.disjoint_left.mpr fun j ja m =>
    (mem_insert.mp m).elim (fun e => ra (e ▸ ja)) (fun jy => yout jy ja)
  have cut := transfer G (N a) (insert r Y) sep
    (fun i hi j hj => neighbor_independent G tri a i j hi hj) iy
  have aweight : (∑ j ∈ N a,G.degree j) = 56 := by
    have d (j) (hj : j ∈ N a) : G.degree j=8 := by
      have upper := cap j
      by_contra ne
      exact separate a j (by rw [low a ap]; decide) (by omega) ((G.mem_neighborFinset _ _).mp hj)
    rw [sum_congr rfl d,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,low a ap]
  have yc := sum_le_sum ycost
  rw [sum_const,Nat.nsmul_eq_mul,sy] at yc
  rw [aweight,sum_insert ry,sum_insert ry,sum_congr (s₁:=Y) rfl (fun j hj => dy hj),
    sum_const,Nat.nsmul_eq_mul,sy,highU ru,mass] at cut
  exact bad ⟨fun v => decide (v ∈ N a ∪ insert r Y),by omega⟩

#print axioms double_attachment_cut_86

/-- In a counterexample the outside extension attaches to exactly one of
the two degree-seven neighbors. The exchanged neighborhood has exactly
two representatives, both of degree eight. -/
theorem six_neighbor_single_attachment_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    ∃ a ∈ P, ∃ z ∉ A, G.degree z=8 ∧ G.neighborFinset z ∩ A = {a} ∧
      let T := insert z (A.erase a)
      (∀ y, A\P ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y=T) ∧
      (univ.filter fun v => G.neighborFinset v = T).card = 2 := by
  classical
  intro A
  let N (v : V) := G.neighborFinset v
  let Q := A \ P
  obtain ⟨z,za,dz,meet,dis,forced,many⟩ := six_neighbor_exchange_class_86 G sat order mass cap separate dx unique P inside two low full bad
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have c : N z ∩ A = N z ∩ P := by
    apply Subset.antisymm
    · intro j h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,?_⟩
      by_contra jp
      exact Finset.disjoint_left.mp dis (mem_inter.mp h).1 (mem_sdiff.mpr ⟨(mem_inter.mp h).2,jp⟩)
    · exact fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,inside (mem_inter.mp h).2⟩
  have xz : x ≠ z := by
    intro eq
    have n : Q.card=6 := by
      change (A\P).card=6
      rw [card_sdiff_of_subset inside,G.card_neighborFinset_eq_degree,dx,two]
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    exact Finset.disjoint_left.mp dis (eq ▸ (mem_sdiff.mp hq).1) hq
  have proper : N z ∩ P ≠ P := by
    intro all
    have eq : A∩N z=P := (inter_comm A (N z)).trans (c.trans all)
    have diff : A\N z = A\P := by
      ext j
      simp only [mem_sdiff]
      constructor
      · rintro ⟨ja,jn⟩
        exact ⟨ja,fun jp => jn (mem_inter.mp (eq.symm ▸ jp)).2⟩
      · rintro ⟨ja,jp⟩
        exact ⟨ja,fun jn => jp (eq ▸ mem_inter.mpr ⟨ja,jn⟩)⟩
    change 2≤(univ.filter fun v => N v = insert z (A\N z)).card at many
    rw [diff] at many
    exact bad (double_attachment_cut_86 G sat.prop order mass cap separate dx dz xz za P eq two low many)
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,proper⟩)
  change (N z ∩ P).card < P.card at lt
  have pos : 0 < (N z ∩ P).card := card_pos.mpr meet
  obtain ⟨a,one⟩ := card_eq_one.mp (show (N z∩P).card=1 by omega)
  have aM : a ∈ N z∩P := one ▸ mem_singleton_self _
  obtain ⟨az,ap⟩ := mem_inter.mp aM
  have common := c.trans one
  have diff : A\N z=A.erase a := by
    ext j
    simp only [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨fun e => n (e ▸ az),h⟩
    · rintro ⟨n,h⟩
      exact ⟨h,fun m => n (mem_singleton.mp (common ▸ mem_inter.mpr ⟨m,h⟩))⟩
  let T := insert z (A.erase a)
  let Y := univ.filter fun y => N y = T
  have back : (∀ y, Q ⊆ N y → y≠x → N y=T) ∧ 2 ≤ Y.card := by
    constructor
    · intro y qy yx; exact (forced y qy yx).trans (congrArg (insert z) diff)
    · change 2 ≤ (univ.filter fun y => N y = insert z (A\N z)).card at many
      simpa only [Y,T,diff] using many
  refine ⟨a,ap,z,za,dz,common,back.1,?_⟩
  change Y.card=2
  have nz : z ∉ A.erase a := fun h => za (mem_of_mem_erase h)
  have size : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have tc : T.card=8 := by change (insert z (A.erase a)).card=8; rw [card_insert_of_notMem nz,card_erase_of_mem (inside ap),size]
  have dy (y) (hy : y ∈ Y) : G.degree y=8 :=
    (G.card_neighborFinset_eq_degree _).symm.trans ((congrArg Finset.card (mem_filter.mp hy).2).trans tc)
  have dA (j) (hj : j ∈ N a) : G.degree j=8 := by
    have u := cap j
    by_contra ne
    exact separate a j (by rw [low a ap]; decide) (by omega) ((G.mem_neighborFinset _ _).mp hj)
  have score : (∑ j ∈ N a,G.degree j)=56 := by
    rw [sum_congr rfl dA,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,low a ap]
  have yz {y} (hy : y∈Y) : y ∈ N z := sym ((mem_filter.mp hy).2.symm ▸ mem_insert_self z (A.erase a))
  have sep : Disjoint (N a) Y := Finset.disjoint_left.mpr fun y ya hy =>
    neighbor_independent G sat.prop z a y az (yz hy) ((G.mem_neighborFinset _ _).mp ya)
  have only (y) (hy : y∈Y) : (mask G (N a) y).card ≤ 1 := by
    have sub : mask G (N a) y ⊆ {z} := by
      intro j h
      obtain ⟨jy,ja⟩ := mem_inter.mp h
      change j ∈ N y at jy
      rw [(mem_filter.mp hy).2] at jy
      exact (mem_insert.mp jy).elim mem_singleton.mpr (fun je => False.elim
        (neighbor_independent G sat.prop x a j (inside ap) (mem_of_mem_erase je) ((G.mem_neighborFinset _ _).mp ja)))
    exact (card_le_card sub).trans_eq (card_singleton _)
  have cut := transfer G (N a) Y sep (fun i hi j hj => neighbor_independent G sat.prop a i j hi hj)
    (fun i hi j hj => neighbor_independent G sat.prop z i j (yz hi) (yz hj))
  rw [score,sum_congr rfl dy,sum_const,Nat.nsmul_eq_mul,mass] at cut
  have k := sum_le_sum only
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at k
  have fail : 34<lossOn G univ (fun v => decide (v∈N a ∪ Y)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have floor := back.2
  omega

#print axioms six_neighbor_single_attachment_86

/-- In a five-by-five bipartite remainder with at least seventeen edges,
a row of degree four cannot satisfy these local constraints. Its unique
missing column and a second column must each have degree at most one. -/
private theorem dense_five_by_five (tri : G.CliqueFree 3) (U W Q : Finset V)
    (uc : U.card=5) (wc : W.card=5) (qc : Q.card=6)
    (edges : 17 ≤ ∑ u∈U,(mask G W u).card)
    (floor : ∀ w ∈ W, 2 ≤ (mask G U w).card)
    (rows : ∀ q ∈ Q, 1 ≤ (mask G U q).card ∧ (mask G U q).card + (mask G W q).card = 5)
    (cover : ∀ w ∈ W, ∃ q∈Q, G.Adj q w)
    (miss : ∀ u ∈ U, ∃ q∈Q, ¬ G.Adj q u)
    (leaf : ∀ u∈U, (mask G W u).card ≤ 1 → 5 ≤ (mask G Q u).card)
    (heavy : ∀ w∈W, 4 ≤ (mask G U w).card → 2 ≤ (mask G Q w).card) : False := by
  classical
  have capacity (D : Finset V) {i j : V} (e : G.Adj i j) :
      (mask G D i).card + (mask G D j).card ≤ D.card := by
    have sub : mask G D i ∪ mask G D j ⊆ D := union_subset inter_subset_right inter_subset_right
    have n := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G tri D e)] at n
  obtain ⟨w,ww,large⟩ : ∃ w ∈ W, 4 ≤ (mask G U w).card := by
    by_contra! h
    have n := sum_le_sum (s:=W) (fun w hw => show (mask G U w).card ≤ 3 by have := h w hw; omega)
    rw [sum_const,Nat.nsmul_eq_mul,wc,← internal_sum G U W] at n
    omega
  obtain ⟨q,qq,qw⟩ := cover w ww
  have pair := capacity U qw
  obtain ⟨pos,sz⟩ := rows q qq
  obtain ⟨u,um⟩ := card_pos.mp (show 0<(mask G U q).card by omega)
  obtain ⟨uq,uu⟩ := mem_inter.mp um
  have qu := (G.mem_neighborFinset _ _).mp uq
  have lu := capacity W qu
  have single : (mask G W u).card ≤ 1 := by omega
  let d (i : V) := 5-(mask G W i).card
  have budget : (∑ i∈U,d i) ≤ 8 := by
    have tot := sum_congr (s₁:=U) rfl (fun i _ => show d i+(mask G W i).card=5 from
      Nat.sub_add_cancel ((card_le_card (show mask G W i ⊆ W from inter_subset_right)).trans_eq wc))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,uc] at tot
    omega
  obtain ⟨p,pq,pu⟩ := miss u uu
  let K := mask G U p
  have uk : u ∉ K := fun h => pu ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have ks : K ⊆ U := inter_subset_right
  have avail := sum_le_sum_of_subset (f:=d) (insert_subset uu ks)
  rw [sum_insert uk] at avail
  have wk := (rows p pq).2
  change K.card+(mask G W p).card=5 at wk
  have kpos : 1≤K.card := (rows p pq).1
  have km := card_le_card (show K ⊆ U.erase u from fun j hj =>
    mem_erase.mpr ⟨fun e => uk (e ▸ hj),ks hj⟩)
  rw [card_erase_of_mem uu,uc] at km
  obtain ⟨t,tm⟩ := card_pos.mp (show 0 < (mask G W p).card by omega)
  obtain ⟨tp,tw⟩ := mem_inter.mp tm
  have capT := capacity U ((G.mem_neighborFinset _ _).mp tp)
  change K.card+(mask G U t).card≤U.card at capT
  have lower := floor t tw
  have cost := sum_le_sum (s:=K) (fun i hi => show (mask G W p).card ≤ d i by
    have h := capacity W ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
    dsimp [d]; omega)
  rw [sum_const,Nat.nsmul_eq_mul] at cost
  have k1 : K.card=1 := by
    have k3 : K.card≤3 := by omega
    have du : 4≤d u := by dsimp [d]; omega
    by_contra ne
    have cases : K.card=2 ∨ K.card=3 := by omega
    rcases cases with k|k <;> rw [k] at wk cost <;> omega
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<K.card by omega)
  have vu := ks vm
  have uv : u ≠ v := fun eq => uk (eq ▸ vm)
  have lv := capacity W ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)
  have singleV : (mask G W v).card≤1 := by omega
  have wm : (U \ mask G U w).card ≤ 1 := by rw [card_sdiff_of_subset (show mask G U w ⊆ U from inter_subset_right),uc]; omega
  have avoid {i} (iu : i ∈ U) (n : (mask G W i).card≤1) : i ∈ U\mask G U w := by
    refine mem_sdiff.mpr ⟨iu,fun m => ?_⟩
    have h := capacity Q ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have many := leaf i iu n
    have two := heavy w ww large
    omega
  have sub : {u,v} ⊆ U \ mask G U w := by
    exact insert_subset (avoid uu single) (singleton_subset_iff.mpr (avoid vu singleV))
  have count := card_le_card sub
  rw [card_pair uv] at count; omega

/-- A singleton root with exactly two independent deficient neighbors of
degree seven and six full-degree neighbors always gives a seventeen-edge
deletion cut. -/
theorem six_full_two_sevens_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (two : P.card = 2)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  obtain ⟨a,ap,z,za,dz,common,forced,sy⟩ := six_neighbor_single_attachment_86 G sat order mass cap separate dx unique P inside two low full bad
  let Y := univ.filter fun y => N y = insert z (A.erase a)
  let C := insert x Y
  let U := N a \ {x,z}
  let W := N z \ insert a Y
  let H := U ∪ C
  let S := A ∪ {z}
  let L := N a ∪ Y
  change Y.card=2 at sy
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have ni (v) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have ia : Independent G A := ni x
  have ax := inside ap
  have az : a ∈ N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have xz : x ≠ z := by
    intro e
    have h : N z ∩ A = A := by change N z ∩ N x = N x; simp only [←e,inter_self]
    have ct := congrArg Finset.card (h.symm.trans common)
    rw [card_singleton] at ct
    change (G.neighborFinset x).card=1 at ct
    rw [G.card_neighborFinset_eq_degree,dx] at ct; omega
  have ny {y} (m : y ∈ Y) : N y=insert z (A.erase a) := (mem_filter.mp m).2
  have yz {y} (m : y ∈ Y) : y ∈ N z := sym ((ny m).symm ▸ mem_insert_self _ _)
  have noY : a ∉ Y := by
    intro h
    have n := congrArg Finset.card (ny h)
    rw [card_insert_of_notMem (fun j => za (mem_of_mem_erase j)),card_erase_of_mem ax] at n
    change (G.neighborFinset a).card = (G.neighborFinset x).card - 1 + 1 at n
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dx,low a ap] at n; omega
  have yiA {y} (hy : y ∈ Y) : y ∉ A := by
    intro ya
    exact noY ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨yz hy,ya⟩)) ▸ hy)
  have xy : x ∉ Y := fun m => za (sym (yz m))
  have xn : x ∈ N a := sym ax
  have zn : z ∈ N a := sym az
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree v
  have sizeA : A.card=8 := (size x).trans dx
  have qc : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inside,sizeA,two]
  have cc : C.card=3 := by change (insert x Y).card=3; rw [card_insert_of_notMem xy,sy]
  have uc : U.card=5 := by
    change (N a\{x,z}).card=5
    rw [card_sdiff_of_subset (insert_subset xn (singleton_subset_iff.mpr zn)),card_pair xz,size,low a ap]
  have wc : W.card=5 := by
    change (N z\insert a Y).card=5
    rw [card_sdiff_of_subset (insert_subset az (fun _ hy => yz hy)),card_insert_of_notMem noY,sy,size,dz]
  have wy {w} (m : w∈W) : w∉Y := fun y => (mem_sdiff.mp m).2 (mem_insert_of_mem y)
  have wa {w} (m : w∈W) : w∉A := fun h => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl
    (mem_singleton.mp (common ▸ mem_inter.mpr ⟨(mem_sdiff.mp m).1,h⟩))))
  have wz {w} (m : w∈W) : w≠z := fun e => loop z (e ▸ (mem_sdiff.mp m).1)
  have wx {w} (m : w∈W) : w≠x := fun e => za (sym (e ▸ (mem_sdiff.mp m).1))
  have ua {u} (m : u∈U) : u∉A := fun h => ia a ax u h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1)
  have ux {u} (m : u∈U) : u≠x := fun e => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl e))
  have uz {u} (m : u∈U) : u≠z := fun e => (mem_sdiff.mp m).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have unz {u} (m : u∈U) : u∉N z := fun h => ni a z zn u (mem_sdiff.mp m).1 ((G.mem_neighborFinset _ _).mp h)
  have cn {c} (hc : c∈C) {v} (nv : v ∉ A) (vz : v ≠ z) : ¬G.Adj c v := by
    rcases mem_insert.mp hc with e|y
    · subst c; exact fun h => nv ((G.mem_neighborFinset _ _).mpr h)
    · intro h
      have m : v ∈ N c := (G.mem_neighborFinset _ _).mpr h
      rw [ny y] at m
      exact (mem_insert.mp m).elim vz (fun t => nv (mem_of_mem_erase t))
  have ca {c} (hc : c∈C) : c ∉ A := (mem_insert.mp hc).elim (fun e => e ▸ loop x) yiA
  have cz {c} (hc : c∈C) : c ≠ z := (mem_insert.mp hc).elim (fun e => e ▸ xz) (fun h e => loop z (e ▸ yz h))
  have dUC : Disjoint U C := Finset.disjoint_left.mpr fun u m hc =>
    (mem_insert.mp hc).elim (ux m) (fun h => unz m (yz h))
  have dHW : Disjoint H W := Finset.disjoint_left.mpr fun v hv w =>
    (mem_union.mp hv).elim (fun u => unz u (mem_sdiff.mp w).1)
      (fun c => (mem_insert.mp c).elim (wx w) (wy w))
  have hS {v} (na : v∉A) (ne : v≠z) : v∈Sᶜ := mem_compl.mpr fun s =>
    (mem_union.mp s).elim na (fun h => ne (mem_singleton.mp h))
  have part : H∪W=Sᶜ := by
    have sub : H∪W⊆Sᶜ := by
      intro v m
      rcases mem_union.mp m with h|w
      · exact (mem_union.mp h).elim (fun u => hS (ua u) (uz u)) (fun c => hS (ca c) (cz c))
      · exact hS (wa w) (wz w)
    have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun v va vz => za (mem_singleton.mp vz ▸ va)
    apply eq_of_subset_of_card_le sub
    change (A∪{z})ᶜ.card ≤ (H∪W).card
    rw [card_compl,order,card_union_of_disjoint ds,sizeA,card_singleton,card_union_of_disjoint dHW,
      show H.card=8 by change (U∪C).card=8; rw [card_union_of_disjoint dUC,uc,cc],wc]
  have disAY : Disjoint (N a) Y := Finset.disjoint_left.mpr fun y ya hy =>
    ni z a az y (yz hy) ((G.mem_neighborFinset _ _).mp ya)
  have allHigh (j) (ja : j∈N a) : G.degree j=8 := by
    have up := cap j
    by_contra neq
    exact separate a j (by rw [low a ap]; decide) (by omega) ((G.mem_neighborFinset _ _).mp ja)
  have ydeg (y) (hy : y∈Y) : G.degree y=8 := by
    rw [←size,ny hy,card_insert_of_notMem (fun h => za (mem_of_mem_erase h)),card_erase_of_mem ax,sizeA]
  have maskY (y) (hy : y∈Y) : mask G (N a) y = {z} := by
    apply Subset.antisymm
    · intro j h
      obtain ⟨jy,ja⟩ := mem_inter.mp h
      change j∈N y at jy; rw [ny hy] at jy
      exact (mem_insert.mp jy).elim mem_singleton.mpr (fun r => False.elim
        (ia a ax j (mem_of_mem_erase r) ((G.mem_neighborFinset _ _).mp ja)))
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨sym (yz hy),zn⟩)
  have lcost : lossOn G univ (fun v => decide (v∈L))=36 := by
    have cut := transfer G (N a) Y disAY (ni a)
      (fun i hi j hj => ni z i (yz hi) j (yz hj))
    rw [sum_congr rfl allHigh,sum_const,Nat.nsmul_eq_mul,size,low a ap,
      sum_congr rfl ydeg,sum_const,Nat.nsmul_eq_mul,sy,mass] at cut
    simp only [sum_congr rfl (fun y hy => congrArg Finset.card (maskY y hy)),card_singleton,sum_const,Nat.nsmul_eq_mul,sy] at cut
    change lossOn G univ (fun v => decide (v∈N a ∪ Y))=36
    omega
  have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun _ h m => za (mem_singleton.mp m ▸ h)
  have isz : Independent G {z} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have score : (∑ j∈A,G.degree j)=62 := by
    have spl := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at spl
    simp only [sum_const,Nat.nsmul_eq_mul,two] at spl
    change Q.card*8+2*7=∑ j∈A,G.degree j at spl; omega
  have single : (mask G A z).card=1 := by change (N z∩A).card=1; rw [common,card_singleton]
  have scost : lossOn G univ (fun v => decide (v∈S))=36 := by
    have cut := transfer G A {z} ds ia isz
    rw [score,sum_singleton,sum_singleton,dz,mass,single] at cut
    change lossOn G univ (fun v => decide (v∈A∪{z}))=36; omega
  have ih : Independent G H := by
    intro i hi j hj
    rcases mem_union.mp hi with iu|ic <;> rcases mem_union.mp hj with ju|jc
    · exact ni a i (mem_sdiff.mp iu).1 j (mem_sdiff.mp ju).1
    · exact fun e => cn jc (ua iu) (uz iu) e.symm
    · exact cn ic (ua ju) (uz ju)
    · exact cn ic (ca jc) (cz jc)
  have iw : Independent G W := fun i hi j hj => ni z i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have mH (v) (na : v∉A) (vz : v≠z) : mask G H v=mask G U v := by
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) (subset_union_left (s₁:=U) (s₂:=C)))
    intro j h
    obtain ⟨jv,jh⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jv,(mem_union.mp jh).elim id (fun jc => False.elim (cn jc na vz ((G.mem_neighborFinset _ _).mp jv).symm))⟩
  have uw (w) (hw : w∈W) : mask G Sᶜ w=mask G U w := by
    rw [←part,←mH w (wa hw) (wz hw)]
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) subset_union_left)
    intro j h
    obtain ⟨jw,m⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jw,(mem_union.mp m).elim id (fun jW => False.elim (iw w hw j jW ((G.mem_neighborFinset _ _).mp jw)))⟩
  have edges : (∑ u∈U,(mask G W u).card)=17 := by
    have h := loss_by_sides G S
    rw [scost,←part,volume_union G H W dHW,independent_zero G H ih,independent_zero G W iw] at h
    change 36=(∑ j∈A∪{z},(mask G (A∪{z}) j).card)+_ at h
    rw [volume_union G A {z} ds,independent_zero G A ia,independent_zero G {z} isz,sum_singleton,single,
      sum_congr (s₁:=W) rfl (fun w hw => congrArg Finset.card (mH w (wa hw) (wz hw))),← internal_sum G U W] at h
    omega
  have Lform : L=U∪insert z C := by
    ext i
    simp only [L,U,C,mem_union,mem_insert,mem_sdiff,mem_singleton]
    by_cases ix : i=x <;> by_cases iz : i=z
    · exact False.elim (xz (ix.symm.trans iz))
    · subst i; simp [xn]
    · subst i; simp [zn]
    · simp [ix,iz]
  have qC (q) (hq : q∈Q) : C⊆N q := by
    intro c cm
    rcases mem_insert.mp cm with cx|cy
    · exact cx ▸ sym (mem_sdiff.mp hq).1
    · exact sym ((ny cy).symm ▸ mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hq).2 (e ▸ ap),(mem_sdiff.mp hq).1⟩))
  have qz (q) (hq : q∈Q) : z∉N q := fun m =>
    (mem_sdiff.mp hq).2 ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨sym m,(mem_sdiff.mp hq).1⟩)) ▸ ap)
  have rows (q) (hq : q∈Q) : 1≤(mask G U q).card ∧ (mask G U q).card+(mask G W q).card=5 := by
    have sub : N q⊆Sᶜ := fun j hj => hS (fun ja => ia q (mem_sdiff.mp hq).1 j ja ((G.mem_neighborFinset _ _).mp hj))
      (fun e => qz q hq (e ▸ hj))
    have eq : mask G (H∪W) q = N q := by change N q ∩ (H∪W)=N q; rw [part]; exact inter_eq_left.mpr sub
    have h := mask_add G q H W dHW
    rw [eq,size,full q hq] at h
    change _=(mask G (U∪C) q).card+_ at h
    have mc : mask G C q=C := inter_eq_right.mpr (qC q hq)
    rw [mask_add G q U C dUC,mc,cc] at h
    have ml : mask G L q=mask G H q := by
      ext j
      simp only [mask,Lform,H,mem_inter,mem_union,mem_insert]
      constructor
      · rintro ⟨jq,ju|jz|jc⟩
        · exact ⟨jq,Or.inl ju⟩
        · exact False.elim (qz q hq (jz ▸ jq))
        · exact ⟨jq,Or.inr jc⟩
      · rintro ⟨jq,ju|jc⟩
        · exact ⟨jq,Or.inl ju⟩
        · exact ⟨jq,Or.inr (Or.inr jc)⟩
    have off : q∉L := by
      intro m; rcases mem_union.mp m with qa|qy
      · exact ia a ax q (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qa)
      · exact yiA qy (mem_sdiff.mp hq).1
    have lower := tight_single G bad lcost.le off
    rw [ml,show H=U∪C from rfl,mask_add G q U C dUC,mc,cc,full q hq] at lower
    constructor <;> omega
  have cover (w) (hw : w∈W) : ∃ q∈Q,G.Adj q w := by
    by_contra! none
    let E := Aᶜ.filter fun t => Disjoint (N t) Q
    have one : E.card=1 := six_neighbor_unique_extension_86 G sat order mass cap separate dx unique P inside two low full bad
    have win : w∈E := mem_filter.mpr ⟨mem_compl.mpr (wa hw),Finset.disjoint_left.mpr
      (fun q qw hq => none q hq ((G.mem_neighborFinset _ _).mp qw).symm)⟩
    have zin : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr (fun q qz' hq => qz q hq (sym qz'))⟩
    obtain ⟨t,et⟩ := card_eq_one.mp one
    exact wz hw ((mem_singleton.mp (et ▸ win)).trans (mem_singleton.mp (et ▸ zin)).symm)
  have miss (u) (hu : u∈U) : ∃ q∈Q, ¬ G.Adj q u := by
    by_contra! all
    have n := forced u (fun q hq => (G.mem_neighborFinset _ _).mpr (all q hq).symm) (ux hu)
    have hz : z∈G.neighborFinset u := by rw [n]; exact mem_insert_self _ _
    exact unz hu (sym hz)
  have maskL (w) (hw : w∈W) : (mask G L w).card=(mask G U w).card+1 := by
    have eq : L=H∪{z} := by rw [Lform]; ext v; simp only [H,mem_union,mem_insert,mem_singleton]; tauto
    have dis : Disjoint H {z} := Finset.disjoint_left.mpr (fun v h k =>
      (mem_union.mp h).elim (fun u => uz u (mem_singleton.mp k)) (fun c => cz c (mem_singleton.mp k)))
    have one : mask G {z} w={z} := inter_eq_right.mpr (singleton_subset_iff.mpr (sym (mem_sdiff.mp hw).1))
    rw [eq,mask_add G w H {z} dis,mH w (wa hw) (wz hw),one,card_singleton]
  have d6 (w) (hw : w∈W) : 6≤G.degree w := by
    let δ (j : V) := 8-G.degree j
    have h := sum_congr (s₁:=univ) rfl (fun j _ => show δ j + G.degree j = 8 from Nat.sub_add_cancel (cap j))
    simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at h
    have budget : (∑ j,δ j)=4 := by omega
    have b := sum_le_sum_of_subset (f:=δ) (subset_univ (insert w P))
    rw [sum_insert (fun wp => wa hw (inside wp)),sum_congr (s₁:=P) rfl (fun j hj => show δ j=1 by dsimp [δ]; rw [low j hj]),
      sum_const,Nat.nsmul_eq_mul,two,budget] at b
    dsimp [δ] at b; omega
  have floor (w) (hw : w∈W) : 2≤(mask G U w).card := by
    have off : w∉L := fun m => (mem_union.mp m).elim
      (fun m => ni a z zn w m ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1)) (wy hw)
    have l := tight_single G bad lcost.le off
    rw [maskL w hw] at l
    have d := d6 w hw; omega
  have split (v) : G.degree v = (mask G S v).card+(mask G Sᶜ v).card := by
    have h := mask_add G v S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ v=N v by simp [mask,N],size] at h
    exact h
  have dQP : Disjoint Q P := disjoint_left.mpr fun j h jp => (mem_sdiff.mp h).2 jp
  have partsA : Q∪P=A := by change (A\P)∪P=A; rw [sdiff_union_of_subset inside]
  have base (v) : (mask G S v).card = (mask G Q v).card+(mask G P v).card+(mask G {z} v).card := by
    change (mask G (A∪{z}) v).card=_
    rw [mask_add G v A {z} ds,←partsA,mask_add G v Q P dQP]
  have leaf (u) (hu : u∈U) (small : (mask G W u).card≤1) : 5≤(mask G Q u).card := by
    have uh : u ∈ H := mem_union_left _ hu
    have opp : mask G Sᶜ u=mask G W u := by
      rw [←part]
      apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) subset_union_right)
      intro j h
      obtain ⟨ju,m⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨ju,(mem_union.mp m).elim (fun jh => False.elim (ih u uh j jh ((G.mem_neighborFinset _ _).mp ju))) id⟩
    have nz : mask G {z} u=∅ := eq_empty_iff_forall_notMem.mpr
      (fun j h => unz hu (sym (mem_singleton.mp (mem_inter.mp h).2 ▸ (mem_inter.mp h).1)))
    have d := split u
    rw [allHigh u (mem_sdiff.mp hu).1,base,nz,card_empty,opp] at d
    have mp := (card_le_card (show mask G P u⊆P from inter_subset_right)).trans_eq two
    omega
  have heavy (w) (hw : w∈W) (large : 4≤(mask G U w).card) : 2≤(mask G Q w).card := by
    have off := mem_compl.mp (hS (wa hw) (wz hw))
    have lower := tight_single G bad scost.le off
    have d := split w
    rw [uw w hw] at d
    have bound := cap w
    have cross : 4≤(mask G S w).card := by omega
    have mp : mask G P w ⊆ P.erase a := by
      intro j h
      refine mem_erase.mpr ⟨fun e => ?_,(mem_inter.mp h).2⟩
      have aw : a∈N w := e ▸ (mem_inter.mp h).1
      exact ni z w (mem_sdiff.mp hw).1 a az ((G.mem_neighborFinset _ _).mp aw)
    have l := card_le_card mp
    rw [card_erase_of_mem ap,two] at l
    have k := card_le_card (show mask G {z} w⊆{z} from inter_subset_right)
    rw [card_singleton] at k
    rw [base] at cross
    omega
  exact dense_five_by_five G sat.prop U W Q uc wc qc edges.ge floor rows cover miss leaf heavy

#print axioms six_full_two_sevens_cut_86

/-- If all deficient vertices are independent sevens, an obstruction must
have at least two singleton degree-eight vertices, each adjacent to at
least three of the four deficient vertices. -/
theorem two_triple_roots_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (types : 14 ≤ (univ.image (fun v => G.neighborFinset v)).card)
    (seven : ∀ l, G.degree l < 8 → G.degree l = 7)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let L := univ.filter fun v => G.degree v < 8
    2 ≤ (univ.filter fun x => G.degree x = 8 ∧
      (∀ v, G.neighborFinset v = G.neighborFinset x → v = x) ∧ 3 ≤ (G.neighborFinset x ∩ L).card).card := by
  classical
  intro L
  have h := independent_sevens_obstruction_86 G sat order mass cap types seven separate bad
  apply h.trans
  apply card_le_card
  intro x hx
  obtain ⟨dx,unique,count⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,dx,unique,?_⟩
  let P := G.neighborFinset x ∩ L
  change 2 ≤ P.card at count
  change 3 ≤ P.card
  by_contra! small
  have two : P.card=2 := by omega
  apply bad (six_full_two_sevens_cut_86 G sat order mass cap separate dx unique P inter_subset_left two
    (fun j hj => seven j (mem_filter.mp (mem_inter.mp hj).2).2) ?_)
  intro j h
  apply le_antisymm (cap j) (Nat.le_of_not_gt ?_)
  intro lt
  exact (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_filter.mpr ⟨mem_univ _,lt⟩⟩)

#print axioms two_triple_roots_86

private theorem cut_low_count (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86)
    (cap : ∀ v, G.degree v ≤ 8) (S : Finset V) (low : ∀ v ∈ S, G.degree v < 8) :
    S.card ≤ 4 := by
  classical
  let δ (v : V) := 8-G.degree v
  have deficit := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => show δ v + G.degree v = 8 from Nat.sub_add_cancel (cap v))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at deficit
  have small := sum_le_sum (s:=S) (fun v hv => show 1 ≤ δ v by have h := low v hv; dsimp [δ]; omega)
  have all := sum_le_sum_of_subset (f:=δ) (subset_univ S)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at small
  omega

private theorem five_exchange (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (three : P.card = 3)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (oneE : ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) (G.neighborFinset x \ P)).card = 1)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    let Q := A \ P
    ∃ z ∉ A, G.degree z = 8 ∧ (G.neighborFinset z ∩ P).Nonempty ∧
      Disjoint (G.neighborFinset z) Q ∧
      let T := insert z (A \ G.neighborFinset z)
      (∀ y, Q ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y = T) ∧
      2 ≤ (univ.filter fun y => G.neighborFinset y = T).card := by
  classical
  intro A Q
  let N (v : V) := G.neighborFinset v
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun v => ∀ j ∈ Q, v ∈ N j
  have one : E.card = 1 := oneE
  obtain ⟨z,ez⟩ := card_eq_one.mp one
  have zm : z ∈ E := ez ▸ mem_singleton_self _
  have za : z ∉ A := mem_compl.mp (mem_filter.mp zm).1
  have dis : Disjoint (N z) Q := (mem_filter.mp zm).2
  have size : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card = 5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,size,three]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G sat.prop order mass cap J nine (fun a ha b hb => hi a (sub ha) b (sub hb)))
  have pz : (N z ∩ P).Nonempty := by
    by_contra no
    have ni (j) (ja : j ∈ A) : ¬ G.Adj z j := by
      intro e
      have zj := (G.mem_neighborFinset _ _).mpr e
      by_cases jp : j ∈ P
      · exact no ⟨j,mem_inter.mpr ⟨zj,jp⟩⟩
      · exact Finset.disjoint_left.mp dis zj (mem_sdiff.mpr ⟨ja,jp⟩)
    have ind : Independent G (insert z A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact ni _ hb
      · exact fun e => ni _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ ind
    rw [card_insert_of_notMem za,size] at h
    omega
  have deg : G.degree z = 8 := by
    obtain ⟨p,hp⟩ := pz
    obtain ⟨zp,pl⟩ := mem_inter.mp hp
    have edge := (G.mem_neighborFinset _ _).mp zp
    have d := cap z
    by_contra ne
    exact separate z p (by omega) (by rw [low p pl]; decide) edge
  refine ⟨z,za,deg,pz,dis,?_⟩
  intro T
  have qT : Q ⊆ T := fun j h => mem_insert_of_mem (mem_sdiff.mpr
    ⟨(mem_sdiff.mp h).1,fun nz => Finset.disjoint_left.mp dis nz h⟩)
  have it : Independent G T := by
    intro a ha b hb
    rcases mem_insert.mp ha with az|aa <;> rcases mem_insert.mp hb with bz|bb
    · subst a; subst b; exact G.loopless.irrefl _
    · subst a; exact fun e => (mem_sdiff.mp bb).2 ((G.mem_neighborFinset _ _).mpr e)
    · subst b; exact fun e => (mem_sdiff.mp aa).2 ((G.mem_neighborFinset _ _).mpr e.symm)
    · exact ia _ (mem_sdiff.mp aa).1 _ (mem_sdiff.mp bb).1
  have qn : Q.Nonempty := card_pos.mp (by omega)
  have forced (y) (qy : Q ⊆ N y) (ne : y ≠ x) : N y = T := by
    have out {w} (wy : w ∈ N y) (wa : w ∉ A) : w = z := by
      apply mem_singleton.mp
      rw [← ez]
      refine mem_filter.mpr ⟨mem_compl.mpr wa,Finset.disjoint_left.mpr ?_⟩
      intro j jn jq
      exact neighbor_independent G sat.prop y w j wy (qy jq) ((G.mem_neighborFinset _ _).mp jn)
    obtain ⟨w,wy,wa⟩ := not_subset.mp (show ¬ N y ⊆ A from fun h => ne (unique y (equal_of_neighbor_subset G sat h)))
    have zy : z ∈ N y := out wy wa ▸ wy
    apply complete_to_independent G sat it
    · obtain ⟨j,hj⟩ := qn
      exact fun yt => it _ yt _ (qT hj) ((G.mem_neighborFinset _ _).mp (qy hj))
    · intro t ty
      by_cases ta : t ∈ A
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ta,fun h =>
          neighbor_independent G sat.prop y z t zy ty ((G.mem_neighborFinset _ _).mp h)⟩)
      · exact mem_insert.mpr (Or.inl (out ty ta))
  refine ⟨forced,?_⟩
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound qn
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro t bt
    obtain ⟨j,jq,tj⟩ := mem_biUnion.mp bt
    exact mem_compl.mpr fun at' => ia j (mem_sdiff.mp jq).1 t at' ((G.mem_neighborFinset _ _).mp tj)
  have outside : z ∉ B := by
    intro bz
    obtain ⟨j,jq,zj⟩ := mem_biUnion.mp bz
    exact Finset.disjoint_left.mp dis ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp zj).symm) jq
  have strict := card_lt_card ((Finset.ssubset_iff_of_subset subB).mpr ⟨z,mem_compl.mpr za,outside⟩)
  rw [card_compl,size,order] at strict
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1).symm⟩
  have sub : F.erase x ⊆ univ.filter fun v => N v = T := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,forced v (fun j jq => ?_) (ne_of_mem_erase hv)⟩
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (mem_of_mem_erase hv)).2 j jq)).symm
  have h := card_le_card sub
  rw [card_erase_of_mem xF] at h
  change 2 ≤ (univ.filter fun v => N v = T).card
  omega

private theorem five_attachment (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (three : P.card = 3)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (oneE : ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) (G.neighborFinset x \ P)).card = 1)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let A := G.neighborFinset x
    ∃ a ∈ P, ∃ z ∉ A, G.degree z=8 ∧ G.neighborFinset z ∩ A = {a} ∧
      let T := insert z (A.erase a)
      (∀ y, A\P ⊆ G.neighborFinset y → y ≠ x → G.neighborFinset y=T) ∧
      (univ.filter fun v => G.neighborFinset v = T).card = 2 := by
  classical
  intro A
  let N (v : V) := G.neighborFinset v
  let Q := A \ P
  obtain ⟨z,za,dz,meet,dis,forced,many⟩ := five_exchange G sat order mass cap separate dx unique P inside three low full oneE bad
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have c : N z ∩ A = N z ∩ P := by
    apply Subset.antisymm
    · intro j h
      refine mem_inter.mpr ⟨(mem_inter.mp h).1,?_⟩
      by_contra jp
      exact Finset.disjoint_left.mp dis (mem_inter.mp h).1 (mem_sdiff.mpr ⟨(mem_inter.mp h).2,jp⟩)
    · exact fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,inside (mem_inter.mp h).2⟩
  let T₀ := insert z (A\N z)
  let Y₀ := univ.filter fun y => N y = T₀
  have disjoint : Disjoint P Y₀ := Finset.disjoint_left.mpr fun p hp hy => by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by
      change 0<(A\P).card
      rw [card_sdiff_of_subset inside,G.card_neighborFinset_eq_degree,dx,three]; decide)
    have qp : q ∈ N p := (mem_filter.mp hy).2.symm ▸ mem_insert_of_mem (mem_sdiff.mpr
      ⟨(mem_sdiff.mp hq).1,fun h => Finset.disjoint_left.mp dis h hq⟩)
    exact neighbor_independent G sat.prop x p q (inside hp) (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qp)
  have alt : ∃ y ∈ Y₀, G.degree y = 8 := by
    by_contra! no
    have lb := cut_low_count G order mass cap (P∪Y₀) (by
      intro j m
      exact (mem_union.mp m).elim (fun hp => by rw [low j hp]; decide)
        (fun hy => lt_of_le_of_ne (cap j) (no j hy)))
    rw [card_union_of_disjoint disjoint,three] at lb
    change 2 ≤ Y₀.card at many
    omega
  obtain ⟨y,hy,dy⟩ := alt
  have ts := congrArg Finset.card (mem_filter.mp hy).2
  change (G.neighborFinset y).card=(insert z (A\N z)).card at ts
  rw [G.card_neighborFinset_eq_degree,dy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1),
    card_sdiff,c] at ts
  have sz : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  change 8 = A.card - (N z ∩ P).card + 1 at ts
  rw [sz] at ts
  have pos : 0 < (N z ∩ P).card := card_pos.mpr meet
  obtain ⟨a,one⟩ := card_eq_one.mp (show (N z∩P).card=1 by omega)
  have aM : a ∈ N z∩P := one ▸ mem_singleton_self _
  obtain ⟨az,ap⟩ := mem_inter.mp aM
  have common := c.trans one
  have diff : A\N z=A.erase a := by
    ext j
    simp only [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨fun e => n (e ▸ az),h⟩
    · rintro ⟨n,h⟩
      exact ⟨h,fun m => n (mem_singleton.mp (common ▸ mem_inter.mpr ⟨m,h⟩))⟩
  let T := insert z (A.erase a)
  let Y := univ.filter fun y => N y = T
  have back : (∀ y, Q ⊆ N y → y≠x → N y=T) ∧ 2 ≤ Y.card := by
    constructor
    · intro y qy yx; exact (forced y qy yx).trans (congrArg (insert z) diff)
    · change 2 ≤ (univ.filter fun y => N y = insert z (A\N z)).card at many
      simpa only [Y,T,diff] using many
  refine ⟨a,ap,z,za,dz,common,back.1,?_⟩
  change Y.card=2
  have nz : z ∉ A.erase a := fun h => za (mem_of_mem_erase h)
  have size : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have tc : T.card=8 := by change (insert z (A.erase a)).card=8; rw [card_insert_of_notMem nz,card_erase_of_mem (inside ap),size]
  have dy (y) (hy : y ∈ Y) : G.degree y=8 :=
    (G.card_neighborFinset_eq_degree _).symm.trans ((congrArg Finset.card (mem_filter.mp hy).2).trans tc)
  have dA (j) (hj : j ∈ N a) : G.degree j=8 := by
    have u := cap j
    by_contra ne
    exact separate a j (by rw [low a ap]; decide) (by omega) ((G.mem_neighborFinset _ _).mp hj)
  have score : (∑ j ∈ N a,G.degree j)=56 := by
    rw [sum_congr rfl dA,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,low a ap]
  have yz {y} (hy : y∈Y) : y ∈ N z := sym ((mem_filter.mp hy).2.symm ▸ mem_insert_self z (A.erase a))
  have sep : Disjoint (N a) Y := Finset.disjoint_left.mpr fun y ya hy =>
    neighbor_independent G sat.prop z a y az (yz hy) ((G.mem_neighborFinset _ _).mp ya)
  have only (y) (hy : y∈Y) : (mask G (N a) y).card ≤ 1 := by
    have sub : mask G (N a) y ⊆ {z} := by
      intro j h
      obtain ⟨jy,ja⟩ := mem_inter.mp h
      change j ∈ N y at jy
      rw [(mem_filter.mp hy).2] at jy
      exact (mem_insert.mp jy).elim mem_singleton.mpr (fun je => False.elim
        (neighbor_independent G sat.prop x a j (inside ap) (mem_of_mem_erase je) ((G.mem_neighborFinset _ _).mp ja)))
    exact (card_le_card sub).trans_eq (card_singleton _)
  have cut := transfer G (N a) Y sep (fun i hi j hj => neighbor_independent G sat.prop a i j hi hj)
    (fun i hi j hj => neighbor_independent G sat.prop z i j (yz hi) (yz hj))
  rw [score,sum_congr rfl dy,sum_const,Nat.nsmul_eq_mul,mass] at cut
  have k := sum_le_sum only
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at k
  have fail : 34<lossOn G univ (fun v => decide (v∈N a ∪ Y)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have floor := back.2
  omega

private theorem dense_eighteen (tri : G.CliqueFree 3) (U W Q : Finset V)
    (uc : U.card=5) (wc : W.card=5)
    (edges : 18 ≤ ∑ u∈U,(mask G W u).card)
    (rows : ∀ q ∈ Q, 1 ≤ (mask G U q).card ∧ (mask G U q).card + (mask G W q).card = 5)
    (cover : ∀ w ∈ W, ∃ q∈Q, G.Adj q w)
    (miss : ∀ u ∈ U, ∃ q∈Q, ¬ G.Adj q u) : False := by
  classical
  have capacity (D : Finset V) {i j : V} (e : G.Adj i j) :
      (mask G D i).card + (mask G D j).card ≤ D.card := by
    have sub : mask G D i ∪ mask G D j ⊆ D := union_subset inter_subset_right inter_subset_right
    have n := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G tri D e)] at n
  obtain ⟨w,ww,large⟩ : ∃ w ∈ W, 4 ≤ (mask G U w).card := by
    by_contra! h
    have n := sum_le_sum (s:=W) (fun w hw => show (mask G U w).card ≤ 3 by have := h w hw; omega)
    rw [sum_const,Nat.nsmul_eq_mul,wc,← internal_sum G U W] at n
    omega
  obtain ⟨q,qq,qw⟩ := cover w ww
  have pair := capacity U qw
  obtain ⟨pos,sz⟩ := rows q qq
  obtain ⟨u,um⟩ := card_pos.mp (show 0<(mask G U q).card by omega)
  obtain ⟨uq,uu⟩ := mem_inter.mp um
  have qu := (G.mem_neighborFinset _ _).mp uq
  have lu := capacity W qu
  have single : (mask G W u).card ≤ 1 := by omega
  let d (i : V) := 5-(mask G W i).card
  have budget : (∑ i∈U,d i) ≤ 7 := by
    have tot := sum_congr (s₁:=U) rfl (fun i _ => show d i+(mask G W i).card=5 from
      Nat.sub_add_cancel ((card_le_card (show mask G W i ⊆ W from inter_subset_right)).trans_eq wc))
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,uc] at tot
    omega
  obtain ⟨p,pq,pu⟩ := miss u uu
  let K := mask G U p
  have uk : u ∉ K := fun h => pu ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have ks : K ⊆ U := inter_subset_right
  have avail := sum_le_sum_of_subset (f:=d) (insert_subset uu ks)
  rw [sum_insert uk] at avail
  have wk := (rows p pq).2
  change K.card+(mask G W p).card=5 at wk
  have kpos : 1≤K.card := (rows p pq).1
  have km := card_le_card (show K ⊆ U.erase u from fun j hj =>
    mem_erase.mpr ⟨fun e => uk (e ▸ hj),ks hj⟩)
  rw [card_erase_of_mem uu,uc] at km
  have cost := sum_le_sum (s:=K) (fun i hi => show (mask G W p).card ≤ d i by
    have h := capacity W ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
    dsimp [d]; omega)
  rw [sum_const,Nat.nsmul_eq_mul] at cost
  have du : 4 ≤ d u := by dsimp [d]; omega
  have cases : K.card=1 ∨ K.card=2 ∨ K.card=3 ∨ K.card=4 := by omega
  rcases cases with k|k|k|k <;> rw [k] at wk cost <;> omega

/-- A degree-eight vertex with a unique neighborhood with three degree-seven neighbors gives a cut if exactly one exterior vertex avoids its other five neighbors. -/
theorem five_single_extension_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (three : P.card = 3)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8)
    (oneE : ((G.neighborFinset x)ᶜ.filter fun z => Disjoint (G.neighborFinset z) (G.neighborFinset x \ P)).card = 1) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  obtain ⟨a,ap,z,za,dz,common,forced,sy⟩ := five_attachment G sat order mass cap separate dx unique P inside three low full oneE bad
  let Y := univ.filter fun y => N y = insert z (A.erase a)
  let C := insert x Y
  let U := N a \ {x,z}
  let W := N z \ insert a Y
  let H := U ∪ C
  let S := A ∪ {z}
  let L := N a ∪ Y
  change Y.card=2 at sy
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have ni (v) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have ia : Independent G A := ni x
  have ax := inside ap
  have az : a ∈ N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have xz : x ≠ z := by
    intro e
    have h : N z ∩ A = A := by change N z ∩ N x = N x; simp only [←e,inter_self]
    have ct := congrArg Finset.card (h.symm.trans common)
    rw [card_singleton] at ct
    change (G.neighborFinset x).card=1 at ct
    rw [G.card_neighborFinset_eq_degree,dx] at ct; omega
  have ny {y} (m : y ∈ Y) : N y=insert z (A.erase a) := (mem_filter.mp m).2
  have yz {y} (m : y ∈ Y) : y ∈ N z := sym ((ny m).symm ▸ mem_insert_self _ _)
  have noY : a ∉ Y := by
    intro h
    have n := congrArg Finset.card (ny h)
    rw [card_insert_of_notMem (fun j => za (mem_of_mem_erase j)),card_erase_of_mem ax] at n
    change (G.neighborFinset a).card = (G.neighborFinset x).card - 1 + 1 at n
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dx,low a ap] at n; omega
  have yiA {y} (hy : y ∈ Y) : y ∉ A := by
    intro ya
    exact noY ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨yz hy,ya⟩)) ▸ hy)
  have xy : x ∉ Y := fun m => za (sym (yz m))
  have xn : x ∈ N a := sym ax
  have zn : z ∈ N a := sym az
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree v
  have sizeA : A.card=8 := (size x).trans dx
  have qc : Q.card=5 := by change (A\P).card=5; rw [card_sdiff_of_subset inside,sizeA,three]
  have cc : C.card=3 := by change (insert x Y).card=3; rw [card_insert_of_notMem xy,sy]
  have uc : U.card=5 := by
    change (N a\{x,z}).card=5
    rw [card_sdiff_of_subset (insert_subset xn (singleton_subset_iff.mpr zn)),card_pair xz,size,low a ap]
  have wc : W.card=5 := by
    change (N z\insert a Y).card=5
    rw [card_sdiff_of_subset (insert_subset az (fun _ hy => yz hy)),card_insert_of_notMem noY,sy,size,dz]
  have wy {w} (m : w∈W) : w∉Y := fun y => (mem_sdiff.mp m).2 (mem_insert_of_mem y)
  have wa {w} (m : w∈W) : w∉A := fun h => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl
    (mem_singleton.mp (common ▸ mem_inter.mpr ⟨(mem_sdiff.mp m).1,h⟩))))
  have wz {w} (m : w∈W) : w≠z := fun e => loop z (e ▸ (mem_sdiff.mp m).1)
  have wx {w} (m : w∈W) : w≠x := fun e => za (sym (e ▸ (mem_sdiff.mp m).1))
  have ua {u} (m : u∈U) : u∉A := fun h => ia a ax u h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1)
  have ux {u} (m : u∈U) : u≠x := fun e => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl e))
  have uz {u} (m : u∈U) : u≠z := fun e => (mem_sdiff.mp m).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have unz {u} (m : u∈U) : u∉N z := fun h => ni a z zn u (mem_sdiff.mp m).1 ((G.mem_neighborFinset _ _).mp h)
  have cn {c} (hc : c∈C) {v} (nv : v ∉ A) (vz : v ≠ z) : ¬G.Adj c v := by
    rcases mem_insert.mp hc with e|y
    · subst c; exact fun h => nv ((G.mem_neighborFinset _ _).mpr h)
    · intro h
      have m : v ∈ N c := (G.mem_neighborFinset _ _).mpr h
      rw [ny y] at m
      exact (mem_insert.mp m).elim vz (fun t => nv (mem_of_mem_erase t))
  have ca {c} (hc : c∈C) : c ∉ A := (mem_insert.mp hc).elim (fun e => e ▸ loop x) yiA
  have cz {c} (hc : c∈C) : c ≠ z := (mem_insert.mp hc).elim (fun e => e ▸ xz) (fun h e => loop z (e ▸ yz h))
  have dUC : Disjoint U C := Finset.disjoint_left.mpr fun u m hc =>
    (mem_insert.mp hc).elim (ux m) (fun h => unz m (yz h))
  have dHW : Disjoint H W := Finset.disjoint_left.mpr fun v hv w =>
    (mem_union.mp hv).elim (fun u => unz u (mem_sdiff.mp w).1)
      (fun c => (mem_insert.mp c).elim (wx w) (wy w))
  have hS {v} (na : v∉A) (ne : v≠z) : v∈Sᶜ := mem_compl.mpr fun s =>
    (mem_union.mp s).elim na (fun h => ne (mem_singleton.mp h))
  have part : H∪W=Sᶜ := by
    have sub : H∪W⊆Sᶜ := by
      intro v m
      rcases mem_union.mp m with h|w
      · exact (mem_union.mp h).elim (fun u => hS (ua u) (uz u)) (fun c => hS (ca c) (cz c))
      · exact hS (wa w) (wz w)
    have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun v va vz => za (mem_singleton.mp vz ▸ va)
    apply eq_of_subset_of_card_le sub
    change (A∪{z})ᶜ.card ≤ (H∪W).card
    rw [card_compl,order,card_union_of_disjoint ds,sizeA,card_singleton,card_union_of_disjoint dHW,
      show H.card=8 by change (U∪C).card=8; rw [card_union_of_disjoint dUC,uc,cc],wc]
  have disAY : Disjoint (N a) Y := Finset.disjoint_left.mpr fun y ya hy =>
    ni z a az y (yz hy) ((G.mem_neighborFinset _ _).mp ya)
  have allHigh (j) (ja : j∈N a) : G.degree j=8 := by
    have up := cap j
    by_contra neq
    exact separate a j (by rw [low a ap]; decide) (by omega) ((G.mem_neighborFinset _ _).mp ja)
  have ydeg (y) (hy : y∈Y) : G.degree y=8 := by
    rw [←size,ny hy,card_insert_of_notMem (fun h => za (mem_of_mem_erase h)),card_erase_of_mem ax,sizeA]
  have maskY (y) (hy : y∈Y) : mask G (N a) y = {z} := by
    apply Subset.antisymm
    · intro j h
      obtain ⟨jy,ja⟩ := mem_inter.mp h
      change j∈N y at jy; rw [ny hy] at jy
      exact (mem_insert.mp jy).elim mem_singleton.mpr (fun r => False.elim
        (ia a ax j (mem_of_mem_erase r) ((G.mem_neighborFinset _ _).mp ja)))
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨sym (yz hy),zn⟩)
  have lcost : lossOn G univ (fun v => decide (v∈L))=36 := by
    have cut := transfer G (N a) Y disAY (ni a)
      (fun i hi j hj => ni z i (yz hi) j (yz hj))
    rw [sum_congr rfl allHigh,sum_const,Nat.nsmul_eq_mul,size,low a ap,
      sum_congr rfl ydeg,sum_const,Nat.nsmul_eq_mul,sy,mass] at cut
    simp only [sum_congr rfl (fun y hy => congrArg Finset.card (maskY y hy)),card_singleton,sum_const,Nat.nsmul_eq_mul,sy] at cut
    change lossOn G univ (fun v => decide (v∈N a ∪ Y))=36
    omega
  have ds : Disjoint A {z} := Finset.disjoint_left.mpr fun _ h m => za (mem_singleton.mp m ▸ h)
  have isz : Independent G {z} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have score : (∑ j∈A,G.degree j)=61 := by
    have spl := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at spl
    simp only [sum_const,Nat.nsmul_eq_mul,three] at spl
    change Q.card*8+3*7=∑ j∈A,G.degree j at spl; omega
  have single : (mask G A z).card=1 := by change (N z∩A).card=1; rw [common,card_singleton]
  have scost : lossOn G univ (fun v => decide (v∈S))=38 := by
    have cut := transfer G A {z} ds ia isz
    rw [score,sum_singleton,sum_singleton,dz,mass,single] at cut
    change lossOn G univ (fun v => decide (v∈A∪{z}))=38; omega
  have ih : Independent G H := by
    intro i hi j hj
    rcases mem_union.mp hi with iu|ic <;> rcases mem_union.mp hj with ju|jc
    · exact ni a i (mem_sdiff.mp iu).1 j (mem_sdiff.mp ju).1
    · exact fun e => cn jc (ua iu) (uz iu) e.symm
    · exact cn ic (ua ju) (uz ju)
    · exact cn ic (ca jc) (cz jc)
  have iw : Independent G W := fun i hi j hj => ni z i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have mH (v) (na : v∉A) (vz : v≠z) : mask G H v=mask G U v := by
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) (subset_union_left (s₁:=U) (s₂:=C)))
    intro j h
    obtain ⟨jv,jh⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jv,(mem_union.mp jh).elim id (fun jc => False.elim (cn jc na vz ((G.mem_neighborFinset _ _).mp jv).symm))⟩
  have uw (w) (hw : w∈W) : mask G Sᶜ w=mask G U w := by
    rw [←part,←mH w (wa hw) (wz hw)]
    apply Subset.antisymm _ (inter_subset_inter (Subset.rfl) subset_union_left)
    intro j h
    obtain ⟨jw,m⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨jw,(mem_union.mp m).elim id (fun jW => False.elim (iw w hw j jW ((G.mem_neighborFinset _ _).mp jw)))⟩
  have edges : (∑ u∈U,(mask G W u).card)=18 := by
    have h := loss_by_sides G S
    rw [scost,←part,volume_union G H W dHW,independent_zero G H ih,independent_zero G W iw] at h
    change 38=(∑ j∈A∪{z},(mask G (A∪{z}) j).card)+_ at h
    rw [volume_union G A {z} ds,independent_zero G A ia,independent_zero G {z} isz,sum_singleton,single,
      sum_congr (s₁:=W) rfl (fun w hw => congrArg Finset.card (mH w (wa hw) (wz hw))),← internal_sum G U W] at h
    omega
  have Lform : L=U∪insert z C := by
    ext i
    simp only [L,U,C,mem_union,mem_insert,mem_sdiff,mem_singleton]
    by_cases ix : i=x <;> by_cases iz : i=z
    · exact False.elim (xz (ix.symm.trans iz))
    · subst i; simp [xn]
    · subst i; simp [zn]
    · simp [ix,iz]
  have qC (q) (hq : q∈Q) : C⊆N q := by
    intro c cm
    rcases mem_insert.mp cm with cx|cy
    · exact cx ▸ sym (mem_sdiff.mp hq).1
    · exact sym ((ny cy).symm ▸ mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hq).2 (e ▸ ap),(mem_sdiff.mp hq).1⟩))
  have qz (q) (hq : q∈Q) : z∉N q := fun m =>
    (mem_sdiff.mp hq).2 ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨sym m,(mem_sdiff.mp hq).1⟩)) ▸ ap)
  have rows (q) (hq : q∈Q) : 1≤(mask G U q).card ∧ (mask G U q).card+(mask G W q).card=5 := by
    have sub : N q⊆Sᶜ := fun j hj => hS (fun ja => ia q (mem_sdiff.mp hq).1 j ja ((G.mem_neighborFinset _ _).mp hj))
      (fun e => qz q hq (e ▸ hj))
    have eq : mask G (H∪W) q = N q := by change N q ∩ (H∪W)=N q; rw [part]; exact inter_eq_left.mpr sub
    have h := mask_add G q H W dHW
    rw [eq,size,full q hq] at h
    change _=(mask G (U∪C) q).card+_ at h
    have mc : mask G C q=C := inter_eq_right.mpr (qC q hq)
    rw [mask_add G q U C dUC,mc,cc] at h
    have ml : mask G L q=mask G H q := by
      ext j
      simp only [mask,Lform,H,mem_inter,mem_union,mem_insert]
      constructor
      · rintro ⟨jq,ju|jz|jc⟩
        · exact ⟨jq,Or.inl ju⟩
        · exact False.elim (qz q hq (jz ▸ jq))
        · exact ⟨jq,Or.inr jc⟩
      · rintro ⟨jq,ju|jc⟩
        · exact ⟨jq,Or.inl ju⟩
        · exact ⟨jq,Or.inr (Or.inr jc)⟩
    have off : q∉L := by
      intro m; rcases mem_union.mp m with qa|qy
      · exact ia a ax q (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qa)
      · exact yiA qy (mem_sdiff.mp hq).1
    have lower := tight_single G bad lcost.le off
    rw [ml,show H=U∪C from rfl,mask_add G q U C dUC,mc,cc,full q hq] at lower
    constructor <;> omega
  have cover (w) (hw : w∈W) : ∃ q∈Q,G.Adj q w := by
    by_contra! none
    let E := Aᶜ.filter fun t => Disjoint (N t) Q
    have one : E.card=1 := oneE
    have win : w∈E := mem_filter.mpr ⟨mem_compl.mpr (wa hw),Finset.disjoint_left.mpr
      (fun q qw hq => none q hq ((G.mem_neighborFinset _ _).mp qw).symm)⟩
    have zin : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr (fun q qz' hq => qz q hq (sym qz'))⟩
    obtain ⟨t,et⟩ := card_eq_one.mp one
    exact wz hw ((mem_singleton.mp (et ▸ win)).trans (mem_singleton.mp (et ▸ zin)).symm)
  have miss (u) (hu : u∈U) : ∃ q∈Q, ¬ G.Adj q u := by
    by_contra! all
    have n := forced u (fun q hq => (G.mem_neighborFinset _ _).mpr (all q hq).symm) (ux hu)
    have hz : z∈G.neighborFinset u := by rw [n]; exact mem_insert_self _ _
    exact unz hu (sym hz)
  exact dense_eighteen G sat.prop U W Q uc wc edges.ge rows cover miss

#print axioms five_single_extension_cut_86

private theorem adjacent_extensions (ht : G.CliqueFree 3) (mass : G.edgeFinset.card = 86)
    (A P : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (weight : 61 ≤ ∑ a ∈ A, G.degree a) (small : P.card ≤ 3)
    {z w : V} (ne : z ≠ w) (edge : G.Adj z w) (za : z ∉ A) (wa : w ∉ A)
    (dz : G.degree z = 8) (dw : G.degree w = 8)
    (zm : G.neighborFinset z ∩ A ⊆ P) (wm : G.neighborFinset w ∩ A ⊆ P) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  have start := independent_identity G A ind
  have single (t : V) : Independent G {t} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have zd : Disjoint A {z} := disjoint_left.mpr fun a ha hz => za (mem_singleton.mp hz ▸ ha)
  have wd : Disjoint (A∪{z}) {w} := by
    apply Finset.disjoint_left.mpr
    rintro a ha hw
    rw [mem_singleton.mp hw] at ha
    rcases mem_union.mp ha with h|h
    · exact wa h
    · exact ne (mem_singleton.mp h).symm
  have first := shift_into G A {z} zd (single z)
  have second := shift_into G (A∪{z}) {w} wd (single w)
  simp only [sum_singleton,dz,dw,mask_add G w A {z} zd] at first second
  rw [mass] at start
  have cost : (mask G A z).card + (mask G A w).card + (mask G {z} w).card ≤ 4 := by
    have dis := mask_disjoint G ht A edge
    have joint := card_le_card (union_subset zm wm)
    change (mask G A z ∪ mask G A w).card ≤ P.card at joint
    rw [card_union_of_disjoint dis] at joint
    have one := card_le_card (show mask G {z} w ⊆ {z} from inter_subset_right)
    rw [card_singleton] at one; omega
  exact ⟨fun v => decide (v ∈ (A ∪ {z}) ∪ {w}),by omega⟩

/-- Three independent degree-seven neighbors and five full neighbors of a degree-eight singleton root force a cut with at most seventeen monochromatic edges. -/
theorem five_full_three_sevens_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    {x : V} (dx : G.degree x = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (P : Finset V) (inside : P ⊆ G.neighborFinset x) (three : P.card = 3)
    (low : ∀ l ∈ P, G.degree l = 7) (full : ∀ j ∈ G.neighborFinset x \ P, G.degree j = 8) :
    ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Q := A \ P
  let E := Aᶜ.filter fun z => Disjoint (N z) Q
  let B := Q.biUnion N
  let F := univ.filter fun y => ∀ j ∈ Q, y ∈ N j
  have siz : A.card = 8 := (G.card_neighborFinset_eq_degree _).trans dx
  have five : Q.card = 5 := by change (A\P).card = 5; rw [card_sdiff_of_subset inside,siz,three]
  have ia : Independent G A := fun a ha b hb => neighbor_independent G sat.prop x a b ha hb
  have bound (I : Finset V) (hi : Independent G I) : I.card ≤ 8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G sat.prop order mass cap J nine (fun a ha b hb => hi a (sub ha) b (sub hb)))
  have haj := maximum_family G N Q 8 (fun j hj => (G.card_neighborFinset_eq_degree j).trans (full j hj))
    (fun j _ a ha b hb => neighbor_independent G sat.prop j a b ha hb) bound (card_pos.mp (by omega))
  change 16 ≤ B.card + F.card at haj
  have subB : B ⊆ Aᶜ := by
    intro v m
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
    exact mem_compl.mpr fun h => ia j (mem_sdiff.mp hj).1 v h ((G.mem_neighborFinset _ _).mp hv)
  have hB := card_le_card subB
  rw [card_compl,siz,order] at hB
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have no : ¬N y ⊆ A := fun h => yx (unique y (equal_of_neighbor_subset G sat h))
  obtain ⟨z,zy,za⟩ := not_subset.mp no
  have ez : z ∈ E := by
    refine mem_filter.mpr ⟨mem_compl.mpr za,Finset.disjoint_left.mpr ?_⟩
    intro j jz jq
    have jy := ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hy).2 j jq)).symm
    exact neighbor_independent G sat.prop y z j zy ((G.mem_neighborFinset _ _).mpr jy) ((G.mem_neighborFinset _ _).mp jz)
  have pos := card_pos.mpr (show E.Nonempty from ⟨z,ez⟩)
  have weight : (∑ j ∈ A, G.degree j) = 61 := by
    have split := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at split
    simp only [sum_const,Nat.nsmul_eq_mul,three] at split
    change Q.card * 8 + 3 * 7 = ∑ j ∈ A, G.degree j at split
    omega
  have maskSub (w) (hw : w ∈ E) : N w ∩ A ⊆ P := by
    intro j hj
    by_contra jp
    exact Finset.disjoint_left.mp (mem_filter.mp hw).2 (mem_inter.mp hj).1
      (mem_sdiff.mpr ⟨(mem_inter.mp hj).2,jp⟩)
  have outside (w) (hw : w ∈ E) : w ∉ A := mem_compl.mp (mem_filter.mp hw).1
  have high (w) (hw : w ∈ E) : G.degree w = 8 := by
    have hcap := cap w
    by_contra diff
    have deficient : G.degree w < 8 := by omega
    have anti (j) (hj : j ∈ A) : ¬G.Adj w j := by
      intro e
      have jp := maskSub w hw (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hj⟩)
      exact separate w j deficient (by rw [low j jp]; decide) e
    have extended : Independent G (insert w A) := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact G.loopless.irrefl _
      · exact anti _ hb
      · exact fun e => anti _ ha e.symm
      · exact ia _ ha _ hb
    have h := bound _ extended
    rw [card_insert_of_notMem (outside w hw),siz] at h
    omega
  have ie : Independent G E := by
    intro i hi j hj adj
    exact bad (adjacent_extensions G sat.prop mass A P ia weight.ge three.le adj.ne adj
      (outside i hi) (outside j hj) (high i hi) (high j hj) (maskSub i hi) (maskSub j hj))
  have iqe : Independent G (Q∪E) := by
    intro i hi j hj
    rcases mem_union.mp hi with iq|ei <;> rcases mem_union.mp hj with jq|ej
    · exact ia _ (mem_sdiff.mp iq).1 _ (mem_sdiff.mp jq).1
    · exact fun e => disjoint_left.mp (mem_filter.mp ej).2 ((G.mem_neighborFinset _ _).mpr e.symm) iq
    · exact fun e => disjoint_left.mp (mem_filter.mp ei).2 ((G.mem_neighborFinset _ _).mpr e) jq
    · exact ie _ ei _ ej
  have qe : Disjoint Q E := disjoint_left.mpr fun _ jq ej => outside _ ej (mem_sdiff.mp jq).1
  have upper := bound _ iqe
  rw [card_union_of_disjoint qe,five] at upper
  have notOne : E.card ≠ 1 := fun h => bad (five_single_extension_cut_86 G sat order mass cap separate dx unique P inside three low full h)
  -- Hajnal gives additional common neighbors for every exterior vertex avoiding Q.
  let Y := F.erase x
  have xF : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1).symm⟩
  have be : E = Aᶜ\B := by
    change (Aᶜ.filter fun z => Disjoint (N z) Q) = Aᶜ\B
    ext t
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨h,d⟩
      refine ⟨h,fun hb => ?_⟩
      obtain ⟨j,jq,tj⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp d ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp tj).symm) jq
    · rintro ⟨h,d⟩
      exact ⟨h,disjoint_left.mpr fun j jt jq => d (mem_biUnion.mpr
        ⟨j,jq,(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jt).symm⟩)⟩
  have total := congrArg Finset.card be
  rw [card_sdiff_of_subset subB,card_compl,siz,order] at total
  have yc : 1+E.card ≤ Y.card := by change _ ≤ (F.erase x).card; rw [card_erase_of_mem xF]; omega
  have qy (v) (hv : v∈Y) : Q⊆N v := fun j hj =>
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp (mem_of_mem_erase hv)).2 j hj)).symm
  obtain ⟨q0,q0m⟩ := card_pos.mp (show 0<Q.card by omega)
  have yout (v) (hv : v∈Y) : v∉A := fun va =>
    ia v va q0 (mem_sdiff.mp q0m).1 ((G.mem_neighborFinset _ _).mp (qy v hv q0m))
  have toE (v) (hv : v∈Y) {t} (ht : t ∈ N v) (ta : t∉A) : t∈E := by
    refine mem_filter.mpr ⟨mem_compl.mpr ta,disjoint_left.mpr ?_⟩
    intro j jt jq
    exact neighbor_independent G sat.prop v t j ht (qy v hv jq) ((G.mem_neighborFinset _ _).mp jt)
  have sees (v) (hv : v∈Y) : (mask G E v).Nonempty := by
    obtain ⟨t,tv,ta⟩ := not_subset.mp (show ¬ N v ⊆ A from fun sub =>
      ne_of_mem_erase hv (unique v (equal_of_neighbor_subset G sat sub)))
    exact ⟨t,mem_inter.mpr ⟨tv,toE v hv tv ta⟩⟩
  have yp : Disjoint P Y := disjoint_left.mpr fun j jp jy => yout j jy (inside jp)
  have someFull : ∃ v∈Y,G.degree v=8 := by
    by_contra! no
    have ct := cut_low_count G order mass cap (P∪Y) (fun j jm =>
      (mem_union.mp jm).elim (fun h => by rw [low j h]; decide) (fun h => lt_of_le_of_ne (cap j) (no j h)))
    rw [card_union_of_disjoint yp,three] at ct; omega
  have ae : Disjoint A E := disjoint_left.mpr fun _ h e => outside _ e h
  have scoreE := transfer G A E ae ia ie
  have masks (e) (em : e∈E) : mask G A e=mask G P e := by
    apply Subset.antisymm
    · exact fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,maskSub e em h⟩
    · exact fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,inside (mem_inter.mp h).2⟩
  rw [weight,sum_congr rfl high,sum_const,Nat.nsmul_eq_mul,mass,
    sum_congr (s₁:=E) rfl (fun e em => congrArg Finset.card (masks e em))] at scoreE
  have fail : 34<lossOn G univ (fun v => decide (v∈A∪E)) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  -- Missing pairs between P and E include the rectangle seen by any common neighbor.
  have rect (v : V) :
      (∑ e∈E,(mask G P e).card)+(mask G P v).card*(mask G E v).card ≤ 3*E.card := by
    let S := mask G E v
    have split := sum_sdiff (show S⊆E from inter_subset_right) (f:=fun e => (mask G P e).card)
    have first := sum_le_sum (s:=E\S) (fun e _ => (card_le_card (show mask G P e ⊆ P from inter_subset_right)).trans_eq three)
    have second := sum_le_sum (s:=S) (fun e he => show (mask G P e).card+(mask G P v).card ≤ 3 by
      have a := card_le_card (show mask G P e ∪ mask G P v ⊆ P from union_subset inter_subset_right inter_subset_right)
      rwa [card_union_of_disjoint (mask_disjoint G sat.prop P ((G.mem_neighborFinset _ _).mp (mem_inter.mp he).1).symm),three] at a)
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (show S⊆E from inter_subset_right)] at first second
    have le := card_le_card (show S⊆E from inter_subset_right)
    change _ + (mask G P v).card*S.card ≤ _
    rw [Nat.mul_comm (mask G P v).card]; omega
  have envelope (v) (hv : v∈Y) : N v ⊆ Q ∪ (mask G P v ∪ mask G E v) := by
    intro t tv
    by_cases ta : t∈A
    · by_cases tp : t∈P
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨tv,tp⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ta,tp⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨tv,toE v hv tv ta⟩))
  have threeE : E.card=3 := by
    by_contra ne
    have twoE : E.card=2 := by omega
    obtain ⟨v,vm,dv⟩ := someFull
    have sizes := (card_le_card (envelope v vm)).trans (card_union_le _ _)
    have sides := card_union_le (mask G P v) (mask G E v)
    change (G.neighborFinset v).card ≤ _ at sizes
    rw [G.card_neighborFinset_eq_degree,dv,five] at sizes
    have r := rect v
    rw [twoE] at r scoreE
    have mx := (card_le_card (show mask G E v ⊆ E from inter_subset_right)).trans_eq twoE
    have mn := card_pos.mpr (sees v vm)
    have es : (mask G E v).card=1 ∨ (mask G E v).card=2 := by omega
    rcases es with es|es <;> rw [es] at r sides <;> omega
  have noP (v) (hv : v∈Y) : mask G P v=∅ := by
    have r := rect v
    have pos := card_pos.mpr (sees v hv)
    rw [threeE] at r scoreE
    by_contra non
    have k := Nat.mul_pos (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr non)) pos
    omega
  let I := Q∪E
  have sizeI : I.card=8 := by change (Q∪E).card=8; rw [card_union_of_disjoint qe,five,threeE]
  have ny (v) (hv : v∈Y) : N v=I := by
    apply complete_to_independent G sat iqe
    · exact fun vi => iqe v vi _ (mem_union_left _ q0m) ((G.mem_neighborFinset _ _).mp (qy v hv q0m))
    · have h := envelope v hv
      rw [noP v hv,empty_union] at h
      exact h.trans (union_subset_union_right inter_subset_right)
  have allE (e) (em : e∈E) : mask G P e=P := by
    apply eq_of_subset_of_card_le inter_subset_right
    have mx := sum_le_sum (s:=E.erase e) (fun t _ => (card_le_card (show mask G P t ⊆ P from inter_subset_right)).trans_eq three)
    have s := sum_erase_add E (fun t => (mask G P t).card) em
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem em,threeE] at mx
    rw [threeE] at scoreE
    change P.card ≤ (mask G P e).card
    omega
  -- The alternative roots are twins with independent neighborhood I.
  let T := Iᶜ
  let D := T\P
  obtain ⟨J,jY,jc⟩ := exists_subset_card_eq (show 4≤Y.card by omega)
  let Z := insert x J
  let R := D\Z
  have tc : T.card=14 := by change Iᶜ.card=14; rw [card_compl,sizeI,order]
  have pt : P⊆T := fun j jp => mem_compl.mpr fun ji =>
    (mem_union.mp ji).elim (fun jq => (mem_sdiff.mp jq).2 jp) (fun je => outside _ je (inside jp))
  have xt : x∈T := by
    apply mem_compl.mpr
    intro xi
    rcases mem_union.mp xi with xq|xe
    · exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp xq).1)
    · exact disjoint_left.mp (mem_filter.mp xe).2 (mem_sdiff.mp q0m).1 q0m
  have xp : x∉P := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (inside h))
  have zj : x∉J := fun h => ne_of_mem_erase (jY h) rfl
  have zc : Z.card=5 := by change (insert x J).card=5; rw [card_insert_of_notMem zj,jc]
  have zd : Z⊆D := by
    intro v h
    rcases mem_insert.mp h with vx|vj
    · exact vx ▸ mem_sdiff.mpr ⟨xt,xp⟩
    · have vy := jY vj
      exact mem_sdiff.mpr ⟨mem_compl.mpr (fun vi => G.loopless.irrefl v
        ((G.mem_neighborFinset _ _).mp (show v∈N v from (ny v vy).symm ▸ vi))),fun vp => yout v vy (inside vp)⟩
  have dc : D.card=11 := by change (T\P).card=11; rw [card_sdiff_of_subset pt,tc,three]
  have rc : R.card=6 := by change (D\Z).card=6; rw [card_sdiff_of_subset zd,dc,zc]
  have hi (v) (vi : v∈I) : G.degree v=8 := (mem_union.mp vi).elim (full v) (high v)
  have start := independent_identity G I iqe
  rw [mass,sum_congr rfl hi,sum_const,Nat.nsmul_eq_mul,sizeI,loss_by_sides G I,independent_zero G I iqe] at start
  have vt : (∑ j∈T,(mask G T j).card)=44 := by
    change (∑ j∈Iᶜ,(mask G Iᶜ j).card)=44
    omega
  have mp (p) (hp : p∈P) : mask G I p=E := by
    apply Subset.antisymm
    · intro j m
      rcases mem_union.mp (mem_inter.mp m).2 with jq|je
      · exact False.elim (ia p (inside hp) j (mem_sdiff.mp jq).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · exact je
    · intro e em
      have h : p∈mask G P e := (allE e em).symm ▸ hp
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm,mem_union_right _ em⟩
  have degT (p) (pm : p∈P) : (mask G T p).card=4 := by
    have r := mask_add G p I Iᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ p).card=G.degree p by simp [mask],low p pm,mp p pm,threeE] at r
    change (mask G Iᶜ p).card=4; omega
  have dpp : Disjoint D P := disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m
  have dt : D∪P=T := sdiff_union_of_subset pt
  -- Removing the three low vertices removes twelve of the twenty-two residual edges.
  have peel := volume_peel G D P dpp
  rw [dt,vt,independent_zero G P (fun i hi j hj => ia i (inside hi) j (inside hj)),
    sum_congr rfl degT,sum_const,Nat.nsmul_eq_mul,three] at peel
  have off (v) (vz : v∈Z) : (mask G D v).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u um
    obtain ⟨uv,ud⟩ := mem_inter.mp um
    obtain ⟨ut,up⟩ := mem_sdiff.mp ud
    have ui : u∉I := mem_compl.mp ut
    rcases mem_insert.mp vz with vx|vj
    · subst v
      exact ui (mem_union_left _ (mem_sdiff.mpr ⟨uv,up⟩))
    · exact ui (ny v (jY vj) ▸ (show u∈N v from uv))
  have rd : R∪Z=D := sdiff_union_of_subset zd
  have peelZ := volume_peel G R Z (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
  rw [rd,sum_congr rfl off,sum_const_zero] at peelZ
  -- After the five isolated roots are removed, Mantel bounds the remaining five vertices.
  have tr : (G.induce (R : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
  have mantel := tr.card_edgeFinset_le
  have rOrder : Fintype.card (R : Set V)=6 := (Fintype.card_coe R).trans rc
  simp only [rOrder] at mantel
  change (G.induce (R : Set V)).edgeFinset.card ≤ 9 at mantel
  have vol := FiveHighParts.induced_volume G R
  change (∑ u∈R,(mask G R u).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
  omega

#print axioms five_full_three_sevens_cut_86

/-- If the four deficient vertices are independent sevens, two distinct singleton full roots in an obstruction must each see all four. -/
theorem two_quadruple_roots_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (mass : G.edgeFinset.card = 86) (cap : ∀ v, G.degree v ≤ 8)
    (types : 14 ≤ (univ.image (fun v => G.neighborFinset v)).card)
    (seven : ∀ l, G.degree l < 8 → G.degree l = 7)
    (separate : ∀ a b, G.degree a < 8 → G.degree b < 8 → ¬ G.Adj a b)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    let L := univ.filter fun v => G.degree v < 8
    2 ≤ (univ.filter fun x => G.degree x = 8 ∧
      (∀ v, G.neighborFinset v = G.neighborFinset x → v = x) ∧ 4 ≤ (G.neighborFinset x ∩ L).card).card := by
  classical
  intro L
  have h := two_triple_roots_86 G sat order mass cap types seven separate bad
  apply h.trans
  apply card_le_card
  intro x hx
  obtain ⟨dx,unique,count⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,dx,unique,?_⟩
  let P := G.neighborFinset x ∩ L
  change 3 ≤ P.card at count
  change 4 ≤ P.card
  by_contra! small
  have three : P.card=3 := by omega
  apply bad (five_full_three_sevens_cut_86 G sat order mass cap separate dx unique P inter_subset_left three
    (fun j hj => seven j (mem_filter.mp (mem_inter.mp hj).2).2) ?_)
  intro j h
  apply le_antisymm (cap j) (Nat.le_of_not_gt ?_)
  intro lt
  exact (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_filter.mpr ⟨mem_univ _,lt⟩⟩)

#print axioms two_quadruple_roots_86

private theorem four_twin_filter (S : Finset V) (four : S.card=4)
    (pairs : ∀ a∈S, ∃ b∈S,b≠a ∧ G.neighborFinset b=G.neighborFinset a)
    (f : V → Prop) [DecidablePred f]
    (stable : ∀ a b, G.neighborFinset b=G.neighborFinset a → (f b ↔ f a)) :
    (S.filter f).card=0 ∨ (S.filter f).card=2 ∨ (S.filter f).card=4 := by
  classical
  have notOne (D : Finset V) (pair : ∀ a∈D, ∃ b∈D,b≠a) : D.card≠1 := by
    rintro h
    obtain ⟨a,eq⟩ := card_eq_one.mp h
    obtain ⟨b,hb,ne⟩ := pair a (eq ▸ mem_singleton_self _)
    exact ne (mem_singleton.mp (eq ▸ hb))
  have k := notOne (S.filter f) (fun a ha => by
    obtain ⟨b,hb,ne,eq⟩ := pairs a (mem_filter.mp ha).1
    exact ⟨b,mem_filter.mpr ⟨hb,(stable a b eq).2 (mem_filter.mp ha).2⟩,ne⟩)
  have j := notOne (S\S.filter f) (fun a ha => by
    obtain ⟨as',no⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,ne,eq⟩ := pairs a as'
    exact ⟨b,mem_sdiff.mpr ⟨hb,fun m => no (mem_filter.mpr ⟨as',(stable a b eq).1 (mem_filter.mp m).2⟩)⟩,ne⟩)
  rw [card_sdiff_of_subset (filter_subset _ _),four] at j
  have le := (card_le_card (filter_subset f S)).trans_eq four
  omega

/-- For two distinct singleton roots seeing all four low vertices, their remaining
four-sets either overlap in two vertices with four cross incidences, or are
disjoint with twelve or sixteen cross edges, whenever the target cut fails. -/
theorem four_low_pair_profile_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ v,G.degree v≤8)
    (L : Finset V) (four : L.card=4) (low : ∀ l∈L,G.degree l=7)
    (high : ∀ a∉L,G.degree a=8)
    {x y : V} (dx : G.degree x=8) (dy : G.degree y=8)
    (different : G.neighborFinset x ≠ G.neighborFinset y)
    (lx : L⊆G.neighborFinset x) (ly : L⊆G.neighborFinset y)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let Q := G.neighborFinset x\L
    let R := G.neighborFinset y\L
    let k := (Q∩R).card
    let e := ∑ q∈Q,(G.neighborFinset q∩R).card
    (k=2 ∧ e=4) ∨ (k=0 ∧ (e=12 ∨ e=16) ∧ ∃ u∈Q,∀ w∈R,G.Adj u w) := by
  classical
  intro Q R k e
  let N (v : V) := G.neighborFinset v
  have sym {u v} (h : u∈N v) : v∈N u := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have ni (v) : Independent G (N v) := fun a ha b hb => neighbor_independent G ht v a b ha hb
  have alpha (I : Finset V) (h : Independent G I) : I.card≤8 := by
    by_contra! large
    obtain ⟨J,sub,nine⟩ := exists_subset_card_eq (show 9≤I.card by omega)
    exact bad (independent_nine_cut_86 G ht order mass cap J nine (fun a ha b hb => h _ (sub ha) _ (sub hb)))
  have qc : Q.card=4 := by change (N x\L).card=4; rw [card_sdiff_of_subset lx,G.card_neighborFinset_eq_degree,dx,four]
  have rc : R.card=4 := by change (N y\L).card=4; rw [card_sdiff_of_subset ly,G.card_neighborFinset_eq_degree,dy,four]
  have pairs (v) (lv : L⊆N v) (a) (ha : a∈N v\L) : ∃ b∈N v\L,b≠a ∧ N b=N a := by
    obtain ⟨av,al⟩ := mem_sdiff.mp ha
    have da := high a al
    have clean (j) (jm : j∈N a) : G.degree j=8 := high j (fun jl =>
      ni v a av j (lv jl) ((G.mem_neighborFinset _ _).mp jm))
    have n := local_twin_class G ht (by decide : 0<8) cap alpha a da clean
    let T := univ.filter fun b => N b=N a
    change 3*8≤Fintype.card V + T.card at n
    obtain ⟨b,bm,ne⟩ := Finset.exists_mem_ne (s:=T) (by omega) a
    have eq : N b=N a := (mem_filter.mp bm).2
    have db := congrArg Finset.card eq
    change (G.neighborFinset b).card=(G.neighborFinset a).card at db
    simp only [G.card_neighborFinset_eq_degree,da] at db
    exact ⟨b,mem_sdiff.mpr ⟨sym (eq.symm ▸ sym av),fun bl => by have := low b bl; omega⟩,ne,eq⟩
  have stable (v a b : V) (eq : N b=N a) : b∈N v ↔ a∈N v := ⟨fun bv => sym (eq ▸ sym bv),fun av => sym (eq.symm ▸ sym av)⟩
  have common : Q.filter (fun a => a∈N y)=Q∩R := by
    ext i; constructor
    · intro h; obtain ⟨iq,iy⟩ := mem_filter.mp h; exact mem_inter.mpr ⟨iq,mem_sdiff.mpr ⟨iy,(mem_sdiff.mp iq).2⟩⟩
    · intro h; exact mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
  have opts := four_twin_filter G Q qc (pairs x lx) (fun a => a∈N y) (stable y)
  rw [common] at opts
  have no4 : k≠4 := by
    intro both
    have eqQ : Q∩R=Q := eq_of_subset_of_card_le inter_subset_left (by change Q.card≤k; omega)
    have eqR : Q∩R=R := eq_of_subset_of_card_le inter_subset_right (by change R.card≤k; omega)
    have ex : Q∪L=N x := sdiff_union_of_subset lx
    have ey : R∪L=N y := sdiff_union_of_subset ly
    exact different (ex.symm.trans ((congrArg (fun S => S∪L) (eqQ.symm.trans eqR)).trans ey))
  let row (a : V) := (mask G R a).card
  have rows (a) : row a=0 ∨ row a=2 ∨ row a=4 := by
    have h := four_twin_filter G R rc (pairs y ly) (fun b => b∈N a) (stable a)
    have eq : R.filter (fun b => b∈N a)=mask G R a := by ext b; simp [mask,N,and_comm]
    rwa [eq] at h
  have none (a) (aq : a∈Q∩R) : row a=0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro b hb
    exact ni y a (mem_sdiff.mp (mem_inter.mp aq).2).1 b (mem_sdiff.mp (mem_inter.mp hb).2).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1)
  have positive (a) (aq : a∈Q) (ar : a∉R) : row a≠0 := by
    intro zero
    have ay : a∉N y := fun h => ar (mem_sdiff.mpr ⟨h,(mem_sdiff.mp aq).2⟩)
    have no (b) (by' : b∈N y) : ¬G.Adj a b := by
      intro h
      by_cases bl : b∈L
      · exact ni x a (mem_sdiff.mp aq).1 b (lx bl) h
      · exact Finset.notMem_empty b (Finset.card_eq_zero.mp zero ▸ (show b∈mask G R a from mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr h,mem_sdiff.mpr ⟨by',bl⟩⟩) )
    have ind : Independent G (insert a (N y)) := by
      intro i hi j hj; simp only [mem_insert] at hi hj
      rcases hi with rfl|hi <;> rcases hj with rfl|hj
      · exact G.loopless.irrefl _
      · exact no _ hj
      · exact fun h => no _ hi h.symm
      · exact ni _ _ hi _ hj
    have ct := alpha _ ind
    rw [card_insert_of_notMem ay,G.card_neighborFinset_eq_degree,dy] at ct; omega
  change k=0 ∨ k=2 ∨ k=4 at opts
  change (k=2 ∧ (∑ a∈Q,row a)=4) ∨ (k=0 ∧ ((∑ a∈Q,row a)=12 ∨ (∑ a∈Q,row a)=16) ∧ ∃ u∈Q,∀ w∈R,G.Adj u w)
  rcases opts with zero|two|four'
  · right; refine ⟨zero,?_⟩
    have dis : Disjoint Q R := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
    let T := Q.filter fun a => row a=4
    have count := four_twin_filter G Q qc (pairs x lx) (fun a => row a=4) (fun a b eq => by simp only [row,mask,eq])
    have vals (a) (ha : a∈Q) : row a=2+(if a∈T then 2 else 0) := by
      by_cases t : row a=4
      · simp [T,ha,t]
      · have z := positive a ha (fun ar => disjoint_left.mp dis ha ar)
        have v := rows a
        have h : row a=2 := by omega
        simp [T,ha,h]
    have cnt := sum_congr rfl vals
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,qc] at cnt
    have num : (∑ a∈Q,if a∈T then 2 else 0)=2*T.card := by
      rw [← sum_filter]
      have eq : Q.filter (fun a => a∈T)=T := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
      rw [eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    rw [num] at cnt
    change (∑ a∈Q,row a)=4*2+2*T.card at cnt
    change T.card=0 ∨ T.card=2 ∨ T.card=4 at count
    have sep : Disjoint (N y) Q := disjoint_left.mpr fun a ay aq => disjoint_left.mp dis aq (mem_sdiff.mpr ⟨ay,(mem_sdiff.mp aq).2⟩)
    have ry : R∪L=N y := sdiff_union_of_subset ly
    have dm : Disjoint R L := disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m
    have gq (a) (h : a∈Q) : G.degree a=8 := high a (mem_sdiff.mp h).2
    have gr (a) (h : a∈R) : G.degree a=8 := high a (mem_sdiff.mp h).2
    have w : (∑ a∈N y,G.degree a)=60 := by
      rw [←ry,sum_union dm,sum_congr rfl gr,sum_congr rfl low,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,rc,four]
    have m (a) (aq : a∈Q) : mask G (N y) a=mask G R a := by
      apply Subset.antisymm _ (inter_subset_inter Subset.rfl sdiff_subset)
      intro t tm
      exact mem_inter.mpr ⟨(mem_inter.mp tm).1,mem_sdiff.mpr ⟨(mem_inter.mp tm).2,
        fun tl => ni x a (mem_sdiff.mp aq).1 t (lx tl) ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)⟩⟩
    have h := transfer G (N y) Q sep (ni y) (fun i hi j hj => ni x _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1)
    rw [w,sum_congr rfl gq,sum_const,Nat.nsmul_eq_mul,qc,mass,sum_congr (s₁:=Q) rfl (fun a ha => congrArg card (m a ha))] at h
    have fail : 34<lossOn G univ (fun v => decide (v∈N y∪Q)) := Nat.lt_of_not_ge fun le => bad ⟨_,le⟩
    change _ = 2*86 + 4*∑ a∈Q,row a at h
    have alternatives : (∑ a∈Q,row a)=12 ∨ (∑ a∈Q,row a)=16 := by omega
    refine ⟨alternatives,?_⟩
    have enough : 0<T.card := by omega
    obtain ⟨u,ut⟩ := card_pos.mp enough
    obtain ⟨uq,ur⟩ := mem_filter.mp ut
    have eq : mask G R u=R := eq_of_subset_of_card_le inter_subset_right (by change R.card≤row u; omega)
    exact ⟨u,uq,fun w wm => (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ wm)).1⟩
  · left; refine ⟨two,?_⟩
    let D := Q\(Q∩R)
    have sub : Q∩R⊆Q := inter_subset_left
    have dc : D.card=2 := by change (Q\(Q∩R)).card=2; rw [card_sdiff_of_subset sub,qc]; omega
    have row2 (a) (h : a∈D) : row a=2 := by
      have aq := (mem_sdiff.mp h).1
      have non := positive a aq (fun ar => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨aq,ar⟩))
      have subR : mask G R a ⊆ R\(Q∩R) := fun b bm => mem_sdiff.mpr ⟨(mem_inter.mp bm).2,
        fun bc => ni x a (mem_sdiff.mp aq).1 b (mem_sdiff.mp (mem_inter.mp bc).1).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1)⟩
      have le := card_le_card subR
      rw [card_sdiff_of_subset inter_subset_right,rc] at le
      change row a≤4-k at le
      have op := rows a
      omega
    have h := sum_sdiff sub (f:=row)
    rw [sum_congr (s₁:=D) rfl row2,sum_const,Nat.nsmul_eq_mul,dc,sum_congr rfl none,sum_const_zero] at h
    omega
  · exact (no4 four').elim

#print axioms four_low_pair_profile_86

private theorem add_local (S : Finset V) (c : V → Bool) (a : V) (fresh : a∉S) :
    ∃ d : V → Bool, lossOn G (insert a S) d ≤ lossOn G S c+2*((mask G S a).card/2) := by
  classical
  have total : hits G S c a false + hits G S c a true = (mask G S a).card := by
    unfold hits
    rw [← sum_add_distrib]
    have h := sum_congr (s₁:=S) rfl (fun y _ => show
      (if G.Adj a y ∧ false=c y then (1:ℕ) else 0)+(if G.Adj a y ∧ true=c y then 1 else 0)
        = (if G.Adj a y then 1 else 0) by cases c y <;> by_cases e : G.Adj a y <;> simp [e])
    rw [h,sum_boole]
    exact congrArg card (by ext t; simp [mask,and_comm])
  obtain ⟨b,hb⟩ : ∃ b, 2*hits G S c a b ≤ (mask G S a).card := by
    by_cases h : 2*hits G S c a false≤(mask G S a).card
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  exact ⟨Function.update c a b,by rw [insert_loss G S c a fresh]; omega⟩

/-- Two disjoint clean four-sets suffice if each has a vertex seeing all of the other four-set. The assumed seven-vertices are independent. -/
theorem clean_opposite_pivots_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ v,G.degree v≤8)
    (L U W : Finset V) (lc : L.card=4) (uc : U.card=4) (wc : W.card=4)
    (low : ∀ l∈L,G.degree l=7) (high : ∀ j∉L,G.degree j=8)
    (il : ∀ a∈L,∀ b∈L, ¬G.Adj a b)
    (clean : ∀ a∈U∪W, a∉L ∧ ∀ l∈L, ¬G.Adj a l)
    (u w : V) (um : u∈U) (wm : w∈W)
    (uw : ∀ b∈W,G.Adj u b) (wu : ∀ a∈U,G.Adj a w) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let C := U∪W
  let H := Lᶜ
  let M := H\C
  let A := N u
  let B := N w
  let K := A∪B
  let F := H\K
  have ni (j) : Independent G (N j) := fun a ha b hb => neighbor_independent G ht j a b ha hb
  have subH (a) (ac : a∈C) : N a⊆H := fun t tm => mem_compl.mpr fun tl => (clean a ac).2 t tl ((G.mem_neighborFinset _ _).mp tm)
  have highC (a) (ac : a∈C) : G.degree a=8 := high _ (clean a ac).1
  have sz (a) (ac : a∈C) : (N a).card=8 := (G.card_neighborFinset_eq_degree _).trans (highC _ ac)
  have hu : u∈C := mem_union_left _ um
  have hw : w∈C := mem_union_right _ wm
  have a8 : A.card=8 := sz _ hu
  have b8 : B.card=8 := sz _ hw
  have hb : B⊆H := subH _ hw
  have ha : A⊆H := subH _ hu
  have disN {i j} (ij : G.Adj i j) : Disjoint (N i) (N j) := disjoint_left.mpr fun t ti tj =>
    ni i j ((G.mem_neighborFinset _ _).mpr ij) t ti ((G.mem_neighborFinset _ _).mp tj)
  have sep : Disjoint A B := disN (uw w wm)
  have uB : U⊆B := fun i hi => (G.mem_neighborFinset _ _).mpr (wu _ hi).symm
  have wA : W⊆A := fun i hi => (G.mem_neighborFinset _ _).mpr (uw _ hi)
  have ck : C⊆K := union_subset (uB.trans subset_union_right) (wA.trans subset_union_left)
  have kh : K⊆H := union_subset ha hb
  have hc : H.card=18 := by change Lᶜ.card=18; rw [card_compl,order,lc]
  have kc : K.card=16 := by change (A∪B).card=16; rw [card_union_of_disjoint sep,a8,b8]
  have fc : F.card=2 := by change (H\K).card=2; rw [card_sdiff_of_subset kh,hc,kc]
  let c (i : V) := decide (i∈A)
  have zloss : lossOn G K c=0 := by
    apply sum_eq_zero; intro i ik; apply sum_eq_zero; intro j jk
    rcases mem_union.mp ik with ia|ib <;> rcases mem_union.mp jk with ja|jb
    · simp [mono,ni u _ ia _ ja]
    · simp [mono,c,ia,show j∉A from fun h => disjoint_left.mp sep h jb]
    · simp [mono,c,ja,show i∉A from fun h => disjoint_left.mp sep h ib]
    · simp [mono,ni w _ ib _ jb]
  -- A fringe vertex missing every low vertex would extend one of two independent eight-sets.
  have smallH (t) (tf : t∈F) (no : ¬∃ j∈C,G.Adj t j) : (mask G H t).card≤7 := by
    have hitsL : (mask G L t).Nonempty := by
      by_contra absent
      have none (l) (lm : l∈L∪U) : ¬ G.Adj t l := (mem_union.mp lm).elim
        (fun hl e => absent ⟨l,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hl⟩⟩)
        (fun hl e => no ⟨l,mem_union_left _ hl,e⟩)
      have ind : Independent G (insert t (L∪U)) := by
        intro i hi j hj
        simp only [mem_insert,mem_union] at hi hj
        rcases hi with rfl|li|di <;> rcases hj with rfl|lj|dj
        · exact G.loopless.irrefl _
        · exact none _ (mem_union_left _ lj)
        · exact none _ (mem_union_right _ dj)
        · exact fun e => none _ (mem_union_left _ li) e.symm
        · exact il _ li _ lj
        · exact fun e => (clean _ (mem_union_left _ dj)).2 _ li e.symm
        · exact fun e => none _ (mem_union_right _ di) e.symm
        · exact (clean _ (mem_union_left _ di)).2 _ lj
        · exact ni w _ (uB di) _ (uB dj)
      have d : Disjoint L U := disjoint_left.mpr fun i il' iu => (clean _ (mem_union_left _ iu)).1 il'
      have fresh : t∉L∪U := fun m => (mem_union.mp m).elim (mem_compl.mp (mem_sdiff.mp tf).1)
        (fun tu => (mem_sdiff.mp tf).2 (ck (mem_union_left _ tu)))
      exact bad (independent_nine_cut_86 G ht order mass cap _
        (by rw [card_insert_of_notMem fresh,card_union_of_disjoint d,lc,uc]) ind)
    have pos := card_pos.mpr hitsL
    have m := mask_add G t L Lᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ t).card=G.degree t by simp [mask]] at m
    have bound := cap t
    change (mask G Lᶜ t).card≤7
    omega
  have finish (f : V → Bool) (h : lossOn G H f≤10) : False := by
    obtain ⟨d,hd⟩ := extend_cut G H L f disjoint_compl_left
    have e (l) (lm : l∈L) : 2*(G.degree l/2)=6 := by rw [low l lm]
    rw [show H∪L=univ from (union_comm _ _).trans (Finset.union_compl L),sum_congr rfl e,sum_const,Nat.nsmul_eq_mul,lc] at hd
    exact bad ⟨d,by omega⟩
  -- Any clean neighbor of a fringe vertex leaves at most two places on the cheaper side.
  have twoLeft (P Q : Finset V) (ph : P⊆H) (qh : Q⊆H) (dis : Disjoint P Q)
      (q8 : Q.card=8) (i : V) (ih : N i⊆H) (i8 : (N i).card=8)
      (iq : Disjoint (N i) Q) (t : V) (ti : G.Adj t i) : (mask G P t).card≤2 := by
    have src : mask G P t ⊆ H\(N i∪Q) := by
      intro j jm
      obtain ⟨jt,jp⟩ := mem_inter.mp jm
      exact mem_sdiff.mpr ⟨ph jp,fun k => (mem_union.mp k).elim
        (fun ji => ni t i ((G.mem_neighborFinset _ _).mpr ti) j jt ((G.mem_neighborFinset _ _).mp ji))
        (disjoint_left.mp dis jp)⟩
    have ct := card_le_card src
    rwa [card_sdiff_of_subset (union_subset ih qh),hc,card_union_of_disjoint iq,i8,q8] at ct
  have cheap (a : V) (touch : ∃ i∈C,G.Adj a i) : ∃ color, hits G K c a color≤2 := by
    obtain ⟨i,ic,ai⟩ := touch
    have charge (color : Bool) (side : Finset V) (hs : ∀ j∈K,(color=c j ↔ j∈side))
        (bound : (mask G side a).card≤2) : hits G K c a color≤2 := by
      unfold hits; rw [sum_boole]; apply le_trans _ bound; apply card_le_card
      intro j m
      obtain ⟨jk,e,match'⟩ := mem_filter.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(hs j jk).1 match'⟩
    rcases mem_union.mp ic with iu|iw
    · exact ⟨true,charge true A (fun j _ => by simp [c])
        (twoLeft A B ha hb sep b8 i (subH i ic) (sz i ic) (disN (wu _ iu)) a ai)⟩
    · refine ⟨false,charge false B ?_
        (twoLeft B A hb ha sep.symm a8 i (subH i ic) (sz i ic) (disN (uw _ iw).symm) a ai)⟩
      intro j jk
      rcases mem_union.mp jk with ja|jb
      · simp [c,ja,Finset.disjoint_left.mp sep ja]
      · simp [c,jb,show j∉A from fun h => disjoint_left.mp sep h jb]
  have oneTouch (a b : V) (af : a∈F) (bf : b∈F) (ab : a≠b) (pair : F={a,b})
      (touch : ∃ i∈C,G.Adj a i) : False := by
    obtain ⟨color,h⟩ := cheap a touch
    let c₁ := Function.update c a color
    have first := insert_loss G K c a (mem_sdiff.mp af).2 color
    change lossOn G (insert a K) c₁=_ at first
    have fresh : b∉insert a K := fun bm => (mem_insert.mp bm).elim (Ne.symm ab) (mem_sdiff.mp bf).2
    have union : insert b (insert a K)=H := by
      have e : F∪K=H := sdiff_union_of_subset kh
      rw [←e,pair]; ext j; simp [or_left_comm]
    by_cases hitsC : ∃ i∈C,G.Adj b i
    · obtain ⟨color₂,hb₂⟩ := cheap b hitsC
      have second := insert_loss G (insert a K) c₁ b fresh color₂
      have bound : hits G (insert a K) c₁ b color₂≤3 := by
        have eq (j) (jk : j∈K) : c₁ j=c j := Function.update_of_ne
          (fun (ja : j=a) => (mem_sdiff.mp af).2 (ja ▸ jk)) _ _
        unfold hits
        rw [sum_insert (mem_sdiff.mp af).2,sum_congr (s₁:=K) rfl (fun j jk => by rw [eq j jk])]
        change (if G.Adj b a ∧ color₂=c₁ a then 1 else 0)+hits G K c b color₂≤3
        split <;> omega
      rw [union] at second
      exact finish (Function.update c₁ b color₂) (by omega)
    · obtain ⟨f,second⟩ := add_local G (insert a K) c₁ b fresh
      have sub : insert a K⊆H := insert_subset (mem_sdiff.mp af).1 kh
      have le := (card_le_card (show mask G (insert a K) b⊆mask G H b from inter_subset_inter Subset.rfl sub)).trans (smallH b bf hitsC)
      rw [union] at second
      exact finish f (by omega)
  by_cases touch : ∃ a∈F,∃ i∈C,G.Adj a i
  · obtain ⟨a,af,reach⟩ := touch
    have er : (F.erase a).card=1 := by rw [card_erase_of_mem af,fc]
    obtain ⟨b,eb⟩ := card_eq_one.mp er
    have bf := (show b∈F.erase a from eb ▸ mem_singleton_self _)
    exact oneTouch a b af (mem_of_mem_erase bf) (ne_of_mem_erase bf).symm (by rw [←eb,insert_erase af]) reach
  -- Both fringe vertices now miss the biclique. Count the edges after deleting it and L.
  push Not at touch
  have fm : F⊆M := fun t tf => mem_sdiff.mpr ⟨(mem_sdiff.mp tf).1,fun tc => (mem_sdiff.mp tf).2 (ck tc)⟩
  have tm (t) (tf : t∈F) : mask G H t=mask G M t := by
    apply Subset.antisymm _ (inter_subset_inter Subset.rfl sdiff_subset)
    intro j jm
    exact mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_sdiff.mpr ⟨(mem_inter.mp jm).2,
      fun jc => touch t tf j jc ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩⟩
  have uwd : Disjoint U W := disjoint_left.mpr fun i iu iw => disjoint_left.mp sep (wA iw) (uB iu)
  have cc : C.card=8 := by change (U∪W).card=8; rw [card_union_of_disjoint uwd,uc,wc]
  have ch : C⊆H := fun i ic => mem_compl.mpr (clean i ic).1
  have vh := volume_peel G H L disjoint_compl_left
  rw [show H∪L=univ from (union_comm _ _).trans (Finset.union_compl L),independent_zero G L il] at vh
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass,
    sum_congr (s₁:=L) rfl low,sum_const,Nat.nsmul_eq_mul,lc] at vh
  have cell (t) (tc : t∈C) : (mask G C t).card≤4 := by
    rcases mem_union.mp tc with tu|tw
    · have sub : mask G C t⊆W := fun j jm => (mem_union.mp (mem_inter.mp jm).2).elim
        (fun ju => False.elim (ni w _ (uB tu) _ (uB ju) ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))) id
      exact (card_le_card sub).trans_eq wc
    · have sub : mask G C t⊆U := fun j jm => (mem_union.mp (mem_inter.mp jm).2).elim id
        (fun jw => False.elim (ni u _ (wA tw) _ (wA jw) ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)))
      exact (card_le_card sub).trans_eq uc
  have cellSum := sum_le_sum cell
  rw [sum_const,Nat.nsmul_eq_mul,cc] at cellSum
  have peel := volume_peel G M C (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
  have full (t) (tc : t∈C) : (mask G H t).card=8 := congrArg card (inter_eq_left.mpr (subH t tc)) |>.trans (sz t tc)
  rw [show M∪C=H from sdiff_union_of_subset ch,sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,cc] at peel
  have volM : (∑ i∈M,(mask G M i).card)≤20 := by
    change 2*86+0=(∑ i∈H,(mask G H i).card)+2*(4*7) at vh
    omega
  have p := volume_peel G (M\F) F (disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 m)
  rw [sdiff_union_of_subset fm] at p
  have slim := sum_le_sum (s:=F) (fun t tf => show (mask G F t).card≤1 by
    have sub : mask G F t ⊆ F.erase t := fun j jm => mem_erase.mpr ⟨fun eq => by
      subst j; exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1),(mem_inter.mp jm).2⟩
    have n := card_le_card sub; rwa [card_erase_of_mem tf,fc] at n)
  rw [sum_const,Nat.nsmul_eq_mul,fc] at slim
  have total : (∑ z∈F,(mask G M z).card)≤11 := by omega
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp fc
  have af : a∈F := pair ▸ mem_insert_self _ _
  have bf : b∈F := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have budget : (mask G H a).card+(mask G H b).card≤11 := by
    rw [pair,sum_pair ab] at total
    rw [tm a af,tm b bf]; omega
  obtain ⟨d,first⟩ := add_local G K c a (mem_sdiff.mp af).2
  obtain ⟨f,second⟩ := add_local G (insert a K) d b (fun m => (mem_insert.mp m).elim ab.symm (mem_sdiff.mp bf).2)
  have n := card_le_card (show mask G K a⊆mask G H a from inter_subset_inter Subset.rfl kh)
  have m := card_le_card (show mask G (insert a K) b⊆mask G H b from inter_subset_inter Subset.rfl (insert_subset (mem_sdiff.mp af).1 kh))
  have eq : insert b (insert a K)=H := by
    have h : F∪K=H := sdiff_union_of_subset kh
    rw [←h,pair]; ext j; simp [or_left_comm]
  rw [eq] at second
  exact finish f (by omega)

#print axioms clean_opposite_pivots_86


/-- Every obstruction with four independent degree-seven vertices contains two
distinct singleton roots seeing all four. Their other four neighbors overlap in exactly two vertices, and
the two exclusive pairs span a complete bipartite graph. -/
theorem four_low_shared_pair_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (seven : ∀ l,G.degree l<8 → G.degree l=7)
    (separate : ∀ a b,G.degree a<8 → G.degree b<8 → ¬G.Adj a b)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := univ.filter fun v => G.degree v<8
    ∃ x y : V, x≠y ∧ G.degree x=8 ∧ G.degree y=8 ∧
      (∀ v,G.neighborFinset v=G.neighborFinset x → v=x) ∧
      (∀ v,G.neighborFinset v=G.neighborFinset y → v=y) ∧
      L⊆G.neighborFinset x ∧ L⊆G.neighborFinset y ∧
      let Q := G.neighborFinset x\L
      let R := G.neighborFinset y\L
      (Q∩R).card=2 ∧ (∀ a∈Q\R,∀ b∈R\Q,G.Adj a b) := by
  classical
  intro L
  let N (v : V) := G.neighborFinset v
  let S := univ.filter fun v => G.degree v=8 ∧ (∀ a,N a=N v → a=v) ∧ 4≤(N v∩L).card
  have m : 2≤S.card := two_quadruple_roots_86 G sat order mass cap types seven separate bad
  obtain ⟨x,y,xs,ys,xy⟩ := one_lt_card_iff.mp (show 1<S.card by omega)
  obtain ⟨dx,ux,cx⟩ := (mem_filter.mp xs).2
  obtain ⟨dy,uy,cy⟩ := (mem_filter.mp ys).2
  have lt (l) (lm : l∈L) : G.degree l<8 := (mem_filter.mp lm).2
  have upper := cut_low_count G order mass cap L lt
  have cardL : L.card=4 := by have h := card_le_card (show N x∩L⊆L from inter_subset_right); omega
  have contained (v) (h : 4≤(N v∩L).card) : L⊆N v := by
    have eq := eq_of_subset_of_card_le (show N v∩L⊆L from inter_subset_right) (by omega)
    exact fun l lm => (mem_inter.mp (eq.symm ▸ lm)).1
  have lx := contained x cx
  have ly := contained y cy
  have low (l) (lm : l∈L) := seven l (lt l lm)
  have high (a) (al : a∉L) : G.degree a=8 := le_antisymm (cap a) (Nat.le_of_not_gt fun small => al (mem_filter.mpr ⟨mem_univ _,small⟩))
  have cases := four_low_pair_profile_86 G sat.prop order mass cap L cardL low high dx dy (fun eq => xy (uy x eq)) lx ly bad
  refine ⟨x,y,xy,dx,dy,ux,uy,lx,ly,?_⟩
  intro Q R
  let e := ∑ q∈Q,(N q∩R).card
  have qc : Q.card=4 := by change (N x\L).card=4; rw [card_sdiff_of_subset lx,G.card_neighborFinset_eq_degree,dx,cardL]
  have rc : R.card=4 := by change (N y\L).card=4; rw [card_sdiff_of_subset ly,G.card_neighborFinset_eq_degree,dy,cardL]
  change ((Q∩R).card=2 ∧ e=4) ∨ ((Q∩R).card=0 ∧ (e=12 ∨ e=16) ∧ ∃ u∈Q,∀ w∈R,G.Adj u w) at cases
  rcases cases with ⟨two,four⟩|⟨z,_,u,um,uw⟩
  · refine ⟨two,?_⟩
    let D := Q\R
    let T := R\Q
    have szD : D.card=2 := by change (Q\R).card=2; rw [card_sdiff,inter_comm R Q,two,qc]
    have szT : T.card=2 := by change (R\Q).card=2; rw [card_sdiff,two,rc]
    have none (v) (vm : v∈Q∩R) : mask G R v=∅ := eq_empty_iff_forall_notMem.mpr fun j jm =>
      neighbor_independent G sat.prop y v j (mem_sdiff.mp (mem_inter.mp vm).2).1
        (mem_sdiff.mp (mem_inter.mp jm).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    have incl (v) (vm : v∈D) : mask G R v⊆T := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,
      fun jq => neighbor_independent G sat.prop x v j (mem_sdiff.mp (mem_sdiff.mp vm).1).1
        (mem_sdiff.mp jq).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    have ds : Disjoint D (Q∩R) := disjoint_left.mpr (fun _ vd vi => (mem_sdiff.mp vd).2 (mem_inter.mp vi).2)
    have unite : D∪(Q∩R)=Q := by ext j; simp only [D,mem_union,mem_sdiff,mem_inter]; tauto
    change (∑ q∈Q,(mask G R q).card)=4 at four
    rw [←unite,sum_union ds,sum_congr (s₁:=Q∩R) rfl (fun j jm => congrArg card (none j jm)),card_empty,sum_const_zero,add_zero] at four
    intro a am b bm
    have capD := sum_le_sum (s:=D.erase a) (fun j jm => (card_le_card (incl j (mem_of_mem_erase jm))).trans_eq szT)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem am,szD] at capD
    have total := sum_erase_add D (fun j => (mask G R j).card) am
    have eq := eq_of_subset_of_card_le (incl a am) (by omega)
    change b∈T at bm
    have m : b∈mask G R a := eq.symm ▸ bm
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  · exfalso
    have other := four_low_pair_profile_86 G sat.prop order mass cap L cardL low high dy dx
      (fun e => xy (uy x e.symm)) ly lx bad
    have rev : ∃ w∈R,∀ a∈Q,G.Adj w a := by
      rcases other with h|h
      · have hh : (R∩Q).card=2 := h.1
        rw [inter_comm,z] at hh; contradiction
      · exact h.2.2
    obtain ⟨w,wm,wu⟩ := rev
    have clean (a) (am : a∈Q∪R) : a∉L ∧ ∀ l∈L, ¬G.Adj a l := by
      rcases mem_union.mp am with aq|ar
      · exact ⟨(mem_sdiff.mp aq).2, fun l ll => neighbor_independent G sat.prop x a l (mem_sdiff.mp aq).1 (lx ll)⟩
      · exact ⟨(mem_sdiff.mp ar).2, fun l ll => neighbor_independent G sat.prop y a l (mem_sdiff.mp ar).1 (ly ll)⟩
    exact bad (clean_opposite_pivots_86 G sat.prop order mass cap L Q R cardL qc rc low high
      (fun a ha b hb => separate a b (lt a ha) (lt b hb)) clean u w um wm uw (fun a am => (wu a am).symm))

#print axioms four_low_shared_pair_86







#print axioms extend_cut
#print axioms adjacent_nines
#print axioms obstruction_profile
#print axioms degree_nine_from_92
#print axioms frontier_91
#print axioms eight_nines_91
#print axioms six_nines_91
#print axioms only_seven_91
#print axioms maximal_degree_nine_91
#print axioms degree_nine_from_91
#print axioms frontier_90
#print axioms four_nines_90
#print axioms five_nines_90
#print axioms remaining_nines_90
#print axioms nonsaturated_step_from_87
#print axioms six_nines_90
#print axioms seven_nines_90
#print axioms eight_masks_90
#print axioms eight_nines_90
#print axioms maximal_degree_nine_90
#print axioms degree_nine_from_90
#print axioms frontier_89
#print axioms three_nines_89
#print axioms four_five_nines_89
#print axioms remaining_nines_89
#print axioms degree_nine_89_except_six_seven
#print axioms six_nines_89
#print axioms degree_nine_89_except_seven
#print axioms seven_high_cover_89
#print axioms seven_three_neighborhoods_89
#print axioms seven_common_core_89
#print axioms eleven_dense_masks
#print axioms seven_residual_types_89
#print axioms seven_complementary_89
#print axioms seven_column_bound_89
#print axioms seven_three_columns_89
#print axioms seven_missing_edges_89
#print axioms seven_nines_89
#print axioms degree_nine_types_from_89
#print axioms frontier_88
#print axioms few_high_root_88
#print axioms one_to_four_nines_88
#print axioms five_root_88
#print axioms five_twin_classes_88
#print axioms five_common_neighbors_88
#print axioms one_to_five_nines_88
#print axioms six_common_core_88
#print axioms six_high_profiles_88
#print axioms six_uncovered_cut_88
#print axioms six_complementary_88
#print axioms six_two_uncovered_types_88
#print axioms six_four_high_types_cut_88
#print axioms six_two_uncovered_partition_88
#print axioms six_two_uncovered_path_88
#print axioms six_two_uncovered_cut_88
#print axioms six_remaining_profiles_88
#print axioms six_balanced_columns_88
#print axioms six_one_uncovered_cut_88
#print axioms six_uncovered_types_cut_88
#print axioms six_fully_covered_88
#print axioms six_three_common_cut_88
#print axioms six_last_profile_88
#print axioms six_maximal_types_88
#print axioms only_seven_from_88
#print axioms seven_high_cover_88
#print axioms seven_common_core_88
#print axioms seven_four_common_covered_cut_88
#print axioms seven_tight_profiles_88
#print axioms seven_complementary_88
#print axioms seven_balanced_columns_88
#print axioms seven_nines_88
#print axioms maximal_degree_nine_types_from_88
#print axioms regular_obstruction_from_88
#print axioms regular_twin_class
#print axioms regular_eight_types_cut
#print axioms maximal_types_from_88
end Erdos23AdjacentNine
