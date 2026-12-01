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

/-- With eight independent degree-nine vertices and fourteen degree-eight
vertices, the ten four-neighbor masks cannot all avoid a 17-deletion cut.
Every occurring mask and its complement would need exactly four copies. -/
private theorem rule_out_92 (ht : G.CliqueFree 3) (A : Finset V)
    (ia : Independent G A) (size : A.card = 8) (small : Aᶜ.card = 14)
    (da : ∀ x ∈ A, G.degree x = 9) (db : ∀ x ∈ Aᶜ, G.degree x = 8)
    (mass : G.edgeFinset.card = 92) : ∃ c : V → Bool, lossOn G univ c ≤ 34 := by
  classical
  by_contra bad
  let M := mask G A
  let F := Aᶜ.filter (fun x => (M x).card = 4)
  let fiber (P : Finset V) := F.filter (fun x => M x = P)
  obtain ⟨ten,profile⟩ := attachment_profile G ht A ia size small da db mass bad
  change F.card = 10 at ten
  have sub (x) : M x ⊆ A := inter_subset_right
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
    rw [sum_union dis,sum_congr rfl (fun x (hx : x ∈ K) => da x (mem_sdiff.mp hx).1),
      sum_congr rfl (fun x (hx : x ∈ fiber P) => db x (inside x hx)),mass] at cut
    simp only [sum_const,ck,Nat.nsmul_eq_mul] at cut
    by_contra! big
    exact bad ⟨fun x => decide (x ∈ K ∪ fiber P),by omega⟩
  have opposite (x) (hx : x ∈ F) : 4 ≤ (fiber (A \ M x)).card := by
    obtain ⟨out,cx⟩ := mem_filter.mp hx
    have rest := card_sdiff_add_card_inter (G.neighborFinset x) A
    change (G.neighborFinset x \ A).card + (M x).card = _ at rest
    rw [cx,G.card_neighborFinset_eq_degree,db x out] at rest
    have inclusion : G.neighborFinset x \ A ⊆ fiber (A \ M x) := by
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
    have b := card_le_card inclusion
    omega
  have same (x) (hx : x ∈ F) : (fiber (M x)).card = 4 := by
    have opp := opposite x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (fiber (A \ M x)).card by omega)
    obtain ⟨yf,ey⟩ := mem_filter.mp hy
    have k := opposite y yf
    rw [ey,Finset.sdiff_sdiff_eq_self (sub x)] at k
    exact le_antisymm (cap _ (sub x) (mem_filter.mp hx).2) k
  have separate {P Q : Finset V} (ne : P ≠ Q) : Disjoint (fiber P) (fiber Q) :=
    disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
  have opp := opposite x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (fiber (A \ M x)).card by omega)
  obtain ⟨yf,ey⟩ := mem_filter.mp hy
  have neq : M x ≠ M y := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (M x).card by rw [(mem_filter.mp hx).2]; decide)
    intro e
    have hpy : p ∈ M y := e ▸ hp
    rw [ey] at hpy
    exact (mem_sdiff.mp hpy).2 hp
  let U := fiber (M x) ∪ fiber (M y)
  have eight : U.card = 8 := by rw [card_union_of_disjoint (separate neq),same x hx,same y yf]
  have us : U ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have rest := card_sdiff_of_subset us
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (F \ U).card by omega)
  obtain ⟨zf,zu⟩ := mem_sdiff.mp hz
  have zx : M z ≠ M x := fun e => zu (mem_union_left _ (mem_filter.mpr ⟨zf,e⟩))
  have zy : M z ≠ M y := fun e => zu (mem_union_right _ (mem_filter.mpr ⟨zf,e⟩))
  have zs : fiber (M z) ⊆ F \ U := by
    intro w hw
    refine mem_sdiff.mpr ⟨(mem_filter.mp hw).1,?_⟩
    intro wu
    exact (mem_union.mp wu).elim (fun a => disjoint_left.mp (separate zx) hw a)
      (fun a => disjoint_left.mp (separate zy) hw a)
  have b := card_le_card zs
  rw [same z zf] at b
  omega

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

#print axioms extend_cut
#print axioms adjacent_nines
#print axioms obstruction_profile
#print axioms degree_nine_from_92
#print axioms frontier_91
end Erdos23AdjacentNine
