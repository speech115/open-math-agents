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
  have low (x) (hx : x ∈ Aᶜ) : G.degree x ≤ 8 := by
    have bound := cap x
    have ne : G.degree x ≠ 9 := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  have nine (x) (hx : x ∈ A) : G.degree x = 9 := (mem_filter.mp hx).2
  have split := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_congr rfl nine,G.sum_degrees_eq_twice_card_edges,mass] at split
  have slack := sum_congr (s₁ := Aᶜ) rfl (fun x hx => Nat.sub_add_cancel (low x hx))
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_compl,order] at split slack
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
    (outside : T ⊆ Sᶜ) (scores : (∑ x ∈ S, G.degree x) = 72) (mass : G.edgeFinset.card = 91)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    2 * (∑ x ∈ T, G.degree x) ≤ 3 + 4 * (∑ x ∈ T, (mask G S x).card) := by
  classical
  have dis : Disjoint S T := disjoint_left.mpr fun x hx hy => (mem_compl.mp (outside hy)) hx
  have eq := transfer G S T dis ind it
  have fails : 34 < lossOn G univ (fun x => decide (x ∈ S ∪ T)) := by
    by_contra! yes; exact bad ⟨_,yes⟩
  rw [mass,scores] at eq
  omega

/-- If all nine neighbors have degree eight and the whole graph has
minimum degree eight, the root belongs to a twin class of size three or
four. Other vertices outside its neighborhood meet it in four or five
vertices. Saturation is needed to turn containment into equality. -/
private theorem root_twins_91 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V = 22) (minD : ∀ x, 8 ≤ G.degree x) (mass : G.edgeFinset.card = 91)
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
    have h := root_twins_91 G sat order minD mass bad a (da a ha) (fun x hx => db x (low ha hx))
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
    (fun x hx => mem_compl.mpr (outside x (subsetA hx))) score mass bad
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

#print axioms extend_cut
#print axioms adjacent_nines
#print axioms obstruction_profile
#print axioms degree_nine_from_92
#print axioms frontier_91
#print axioms eight_nines_91
#print axioms six_nines_91
#print axioms only_seven_91
end Erdos23AdjacentNine
