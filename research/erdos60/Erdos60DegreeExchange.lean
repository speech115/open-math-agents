import Mathlib

/-!
# Edge exchanges for the two-four-cycle problem

Minimize the sum of squared degrees among graphs of a fixed order with one
edge above the four-cycle extremal number and exactly one four-cycle.
A cheaper replacement edge must produce at least two four-cycles.
-/

open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace Erdos60DegreeExchange

private abbrev degreeAt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) := (G.neighborSet v).ncard

private theorem degreeAt_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degreeAt G v = G.degree v := Set.ncard_eq_toFinset_card' _

def energy {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := ∑ z, (degreeAt G z) ^ 2

def OneSquare {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = extremalNumber n (cycleGraph 4) + 1 ∧ G.copyCount (cycleGraph 4) = 1

def Minimal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  OneSquare G ∧ ∀ H : SimpleGraph (Fin n), OneSquare H → energy G ≤ energy H

private theorem degree_add_left {n : ℕ} (F : SimpleGraph (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (hn : ¬F.Adj a b) :
    degreeAt (F ⊔ edge a b) a = degreeAt F a + 1 := by
  have h : (F ⊔ edge a b).neighborSet a = insert b (F.neighborSet a) := by
    ext w
    simp only [mem_neighborSet, Set.mem_insert_iff, sup_adj, edge_adj]
    grind
  exact (congrArg Set.ncard h).trans (Set.ncard_insert_of_notMem hn (Set.toFinite _))

theorem energy_add_edge {n : ℕ} (F : SimpleGraph (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (hn : ¬F.Adj a b) :
    energy (F ⊔ edge a b) = energy F + 2 * (F.degree a + F.degree b) + 2 := by
  have ha := degree_add_left F hab hn
  have hb : degreeAt (F ⊔ edge a b) b = degreeAt F b + 1 := by
    rw [edge_comm a b]
    exact degree_add_left F hab.symm (fun h => hn h.symm)
  have h (z : Fin n) : degreeAt (F ⊔ edge a b) z ^ 2 = degreeAt F z ^ 2 +
      (if z = a then 2 * degreeAt F a + 1 else 0) +
      (if z = b then 2 * degreeAt F b + 1 else 0) := by
    by_cases hz : z = a
    · subst z; simp [hab, ha]; ring
    by_cases hz' : z = b
    · subst z; simp [hab.symm, hb]; ring
    have he : (F ⊔ edge a b).neighborSet z = F.neighborSet z := by
      ext w
      simp [edge_adj, hz, hz']
    simp [hz, hz', degreeAt, he]
  simp only [energy, h, sum_add_distrib]
  simp [degreeAt_eq]
  omega

private theorem edge_count {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private theorem edge_count_add {n : ℕ} (F : SimpleGraph (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (hn : ¬F.Adj a b) :
    (F ⊔ edge a b).edgeSet.ncard = F.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne hab, Set.union_singleton]
  exact Set.ncard_insert_of_notMem (by simpa using hn) (Set.toFinite _)

theorem exists_minimal {n : ℕ} (h : ∃ G : SimpleGraph (Fin n), OneSquare G) :
    ∃ G : SimpleGraph (Fin n), Minimal G := by
  have hex : ∃ k, ∃ G : SimpleGraph (Fin n), OneSquare G ∧ energy G = k := by
    obtain ⟨G, hG⟩ := h
    exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, hG, hE⟩ := Nat.find_spec hex
  refine ⟨G, hG, fun H hH => ?_⟩
  rw [hE]
  exact Nat.find_min' hex ⟨H, hH, rfl⟩

/-- Both degree sums are evaluated after removing the old edge. The two
candidate edges may share an endpoint or be disjoint. -/
theorem cheaper_pair_forces_two {n : ℕ} (F : SimpleGraph (Fin n)) {a b x y : Fin n}
    (hab : a ≠ b) (hnab : ¬F.Adj a b) (hxy : x ≠ y) (hnxy : ¬F.Adj x y)
    (hmin : Minimal (F ⊔ edge a b))
    (hcheap : F.degree x + F.degree y < F.degree a + F.degree b) :
    2 ≤ (F ⊔ edge x y).copyCount (cycleGraph 4) := by
  have hold := hmin.1.1
  rw [edge_count_add F hab hnab] at hold
  have hnew : (F ⊔ edge x y).edgeSet.ncard = extremalNumber n (cycleGraph 4) + 1 := by
    rw [edge_count_add F hxy hnxy]
    omega
  by_contra! hfew
  have hpos : 0 < (F ⊔ edge x y).copyCount (cycleGraph 4) := by
    apply copyCount_pos.mpr
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    rw [Fintype.card_fin, ← edge_count, hnew]
    omega
  have hle := hmin.2 _ ⟨hnew, by omega⟩
  rw [energy_add_edge F hab hnab, energy_add_edge F hxy hnxy] at hle
  omega

/-- Every fixed-order counterexample yields a minimizing witness at precisely
one edge above the extremal number. -/
theorem minimal_of_counterexample {n : ℕ} {G : SimpleGraph (Fin n)}
    (hex : extremalNumber n (cycleGraph 4) < G.edgeSet.ncard)
    (hfew : G.copyCount (cycleGraph 4) < 2) : ∃ H : SimpleGraph (Fin n), Minimal H := by
  have hn : cycleGraph 4 ≠ ⊥ := by
    intro h
    have he : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at he
    exact he
  have hpos : 0 < G.copyCount (cycleGraph 4) := by
    apply copyCount_pos.mpr
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    simpa only [Fintype.card_fin, ← edge_count] using hex
  have bound := card_edgeFinset_le_extremalNumber (free_killCopies (G := G) hn)
  have deficit := le_card_edgeFinset_killCopies_add_copyCount (G := G) (H := cycleGraph 4)
  rw [Fintype.card_fin, ← edge_count] at bound
  rw [← edge_count, ← edge_count] at deficit
  apply exists_minimal
  refine ⟨G, ?_, by omega⟩
  omega

/-- Ordered internal vertices of a length-three walk. For distinct,
nonadjacent endpoints in a simple graph all four vertices are distinct. -/
def paths {n : ℕ} (F : SimpleGraph (Fin n)) (x y : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => F.Adj x p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 y

private def rotation (i j k : Fin 4) : Fin 4 := if j = i - 1 then i + k else i - k

private theorem orient_square (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
    ∃ e : cycleGraph 4 ≃g cycleGraph 4, e 0 = i ∧ e 3 = j := by
  have allCases : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
      rotation a b 0 = a ∧ rotation a b 3 = b ∧
      Function.Bijective (rotation a b) ∧
      ∀ u v, (cycleGraph 4).Adj (rotation a b u) (rotation a b v) ↔ (cycleGraph 4).Adj u v := by
    decide +kernel
  obtain ⟨h0,h3,hbij,hrel⟩ := allCases i j h
  let e : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.ofBijective (rotation i j) hbij, map_rel_iff' := hrel _ _ }
  exact ⟨e,h0,h3⟩

/-- Anchor a copy at the newly added edge, with the two endpoints in a
prescribed order. This works even if the four vertices also span chords. -/
private theorem rooted_copy {n : ℕ} (F : SimpleGraph (Fin n)) (x y : Fin n)
    (hfree : (cycleGraph 4).Free F) (S : (F ⊔ edge x y).Subgraph) (e : cycleGraph 4 ≃g S.coe) :
    ∃ f : (cycleGraph 4).Copy (F ⊔ edge x y), f 0 = x ∧ f 3 = y ∧ f.toSubgraph = S := by
  have hxy : S.Adj x y := by
    by_contra hm
    apply hfree
    refine ⟨⟨⟨fun k => (e k).val, ?_⟩, Subtype.val_injective.comp e.injective⟩⟩
    intro i j hij
    have hs : S.Adj (e i).val (e j).val := e.map_rel_iff.mpr hij
    rcases S.adj_sub hs with h | h
    · exact h
    · rcases (edge_adj .. |>.mp h).1 with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact (hm ((congrArg₂ S.Adj hl hr).mp hs)).elim
      · exact (hm (S.symm.symm _ _ ((congrArg₂ S.Adj hl hr).mp hs))).elim
  let X : S.verts := ⟨x, S.edge_vert hxy⟩
  let Y : S.verts := ⟨y, S.edge_vert (S.symm.symm _ _ hxy)⟩
  have hij : (cycleGraph 4).Adj (e.symm X) (e.symm Y) := e.symm.map_rel_iff.mpr hxy
  obtain ⟨r, h0, h3⟩ := orient_square _ _ hij
  let m := e.comp r
  let f : (cycleGraph 4).Copy (F ⊔ edge x y) :=
    ⟨S.hom.comp m.toHom, Subgraph.hom_injective.comp m.injective⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · change (e (r 0)).val = x
    rw [h0]; simp [X]
  · change (e (r 3)).val = y
    rw [h3]; simp [Y]
  · simp [f, Copy.toSubgraph, Subgraph.map_comp]

theorem copies_le_paths {n : ℕ} (F : SimpleGraph (Fin n)) (x y : Fin n)
    (hfree : (cycleGraph 4).Free F) :
    (F ⊔ edge x y).copyCount (cycleGraph 4) ≤ (paths F x y).card := by
  let G := F ⊔ edge x y
  let R (p : Fin n × Fin n) (f : (cycleGraph 4).Copy G) : Prop :=
    f 0 = x ∧ f 1 = p.1 ∧ f 2 = p.2 ∧ f 3 = y
  let build (p : Fin n × Fin n) : G.Subgraph :=
    if h : ∃ f, R p f then h.choose.toSubgraph else ⊥
  unfold copyCount
  apply card_le_card_of_surjOn build
  intro S hS
  obtain ⟨e⟩ := (mem_filter.mp hS).2
  obtain ⟨f,h0,h3,hsub⟩ := rooted_copy F x y hfree S e
  let p := (f 1, f 2)
  have hR : R p f := ⟨h0,rfl,rfl,h3⟩
  have old {i j : Fin 4} (hij : (cycleGraph 4).Adj i j)
      (hne : ¬((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))) : F.Adj (f i) (f j) := by
    rcases f.toHom.map_adj hij with hold | h
    · exact hold
    · change (edge x y).Adj (f i) (f j) at h
      rcases ((edge_adj ..).mp h).1 with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact (hne (Or.inl ⟨f.injective (ha.trans h0.symm), f.injective (hb.trans h3.symm)⟩)).elim
      · exact (hne (Or.inr ⟨f.injective (ha.trans h3.symm), f.injective (hb.trans h0.symm)⟩)).elim
  refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · change F.Adj x (f 1) ∧ F.Adj (f 1) (f 2) ∧ F.Adj (f 2) y
    refine ⟨?_, old (by decide) (by decide), ?_⟩
    · simpa only [h0] using old (i := 0) (j := 1) (by decide) (by decide)
    · simpa only [h3] using old (i := 2) (j := 3) (by decide) (by decide)
  · have hex : ∃ g, R p g := ⟨f,hR⟩
    have h := hex.choose_spec
    have heq : hex.choose = f := by
      apply Copy.ext
      intro i
      fin_cases i
      · exact h.1.trans h0.symm
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.trans h3.symm
    simpa only [build, dif_pos hex, heq] using hsub

theorem cheaper_pair_forces_two_paths {n : ℕ} (F : SimpleGraph (Fin n)) {a b x y : Fin n}
    (hfree : (cycleGraph 4).Free F) (hab : a ≠ b) (hnab : ¬F.Adj a b)
    (hxy : x ≠ y) (hnxy : ¬F.Adj x y) (hmin : Minimal (F ⊔ edge a b))
    (hcheap : F.degree x + F.degree y < F.degree a + F.degree b) :
    2 ≤ (paths F x y).card :=
  (cheaper_pair_forces_two F hab hnab hxy hnxy hmin hcheap).trans (copies_le_paths F x y hfree)

/-- Recover an extremal four-cycle-free predecessor of a minimizing witness.
Every missing pair of smaller endpoint-degree sum in that same predecessor
is joined by at least two distinct three-edge paths. -/
theorem obstruction_of_counterexample {n : ℕ} {G : SimpleGraph (Fin n)}
    (hex : extremalNumber n (cycleGraph 4) < G.edgeSet.ncard)
    (hfew : G.copyCount (cycleGraph 4) < 2) :
    ∃ (F : SimpleGraph (Fin n)) (a b : Fin n), (cycleGraph 4).Free F ∧
      F.edgeSet.ncard = extremalNumber n (cycleGraph 4) ∧ a ≠ b ∧ ¬F.Adj a b ∧
      Minimal (F ⊔ edge a b) ∧ ∀ x y : Fin n, x ≠ y → ¬F.Adj x y →
        F.degree x + F.degree y < F.degree a + F.degree b → 2 ≤ (paths F x y).card := by
  obtain ⟨H,hH⟩ := minimal_of_counterexample hex hfew
  let F := H.killCopies (cycleGraph 4)
  have hn : cycleGraph 4 ≠ ⊥ := by
    intro h
    have he : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at he
    exact he
  have hfree : (cycleGraph 4).Free F := free_killCopies hn
  have upper := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin, ← edge_count] at upper
  have low := le_card_edgeFinset_killCopies_add_copyCount (G := H) (H := cycleGraph 4)
  rw [← edge_count, ← edge_count] at low
  change H.edgeSet.ncard ≤ F.edgeSet.ncard + H.copyCount (cycleGraph 4) at low
  obtain ⟨hm,hone⟩ := hH.1
  have hext : F.edgeSet.ncard = extremalNumber n (cycleGraph 4) := by omega
  have sub : F ≤ H := killCopies_le_left
  have missing : ∃ a b : Fin n, H.Adj a b ∧ ¬F.Adj a b := by
    by_contra! h
    have heq := le_antisymm sub h
    rw [heq] at hext
    omega
  obtain ⟨a,b,hab,hnab⟩ := missing
  have sub' : F ⊔ edge a b ≤ H := sup_le sub ((edge_le_iff H).mpr (.inr hab))
  have heq : F ⊔ edge a b = H := by
    apply edgeSet_inj.mp
    apply Set.eq_of_subset_of_ncard_le (edgeSet_mono sub')
    rw [edge_count_add F hab.ne hnab, hext, hm]
  have hmin : Minimal (F ⊔ edge a b) := heq.symm ▸ hH
  exact ⟨F,a,b,hfree,hext,hab.ne,hnab,hmin,fun x y hne hnot hcheap =>
    cheaper_pair_forces_two_paths F hfree hab.ne hnab hne hnot hmin hcheap⟩

/-- McKay's eight-vertex graph6 entry GCpdRg, with the edge 1--7 removed. -/
def exampleBase : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j =>
  (i,j) ∈ ([(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(2,6),(4,6),(2,7),(3,7),(5,7)] :
    List (Fin 8 × Fin 8))

private instance : DecidableRel exampleBase.Adj := by unfold exampleBase; infer_instance

theorem example_free : (cycleGraph 4).Free exampleBase := by
  have backtrack : ∀ i j k l : Fin 8, exampleBase.Adj i j → exampleBase.Adj j k →
      exampleBase.Adj k l → exampleBase.Adj l i → i = k ∨ j = l := by decide +kernel
  rintro ⟨f⟩
  rcases backtrack (f 0) (f 1) (f 2) (f 3) (f.toHom.map_adj (by decide))
    (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide)) with h | h
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

theorem example_paths : paths exampleBase 1 7 = {(5,2)} ∧
    paths exampleBase 1 3 = {(4,0),(5,7)} := by
  have h7 : ∀ p : Fin 8 × Fin 8,
      (exampleBase.Adj 1 p.1 ∧ exampleBase.Adj p.1 p.2 ∧ exampleBase.Adj p.2 7) ↔ p = (5,2) := by
    decide +kernel
  have h3 : ∀ p : Fin 8 × Fin 8,
      (exampleBase.Adj 1 p.1 ∧ exampleBase.Adj p.1 p.2 ∧ exampleBase.Adj p.2 3) ↔
        p = (4,0) ∨ p = (5,7) := by decide +kernel
  constructor <;> ext p <;> simp only [paths, mem_filter_univ, mem_singleton, mem_insert]
  · exact h7 _
  · exact h3 _

private def fromList {G : SimpleGraph (Fin 8)} (f : Fin 4 → Fin 8) (hi : Function.Injective f)
    (ha : ∀ i j, (cycleGraph 4).Adj i j → G.Adj (f i) (f j)) : (cycleGraph 4).Copy G :=
  ⟨⟨f, fun {i j} h => ha i j h⟩,hi⟩

private theorem two_copies_of_distinct {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {A : SimpleGraph W} (v w : A.Copy G) (h : v.toSubgraph ≠ w.toSubgraph) :
    2 ≤ G.copyCount A := by
  classical
  let := Fintype.ofFinite {f : A →g G // Function.Injective f}
  rw [copyCount_eq_card_image_copyToSubgraph]
  apply one_lt_card.mpr
  exact ⟨_, mem_image_of_mem _ (mem_univ v), _, mem_image_of_mem _ (mem_univ w), h⟩

/-- The transfer changes the unlabelled cycle count from exactly one to exactly two. -/
theorem example_swap :
    (exampleBase ⊔ edge 1 7).copyCount (cycleGraph 4) = 1 ∧
    (exampleBase ⊔ edge 1 3).copyCount (cycleGraph 4) = 2 := by
  have upper7 := copies_le_paths exampleBase 1 7 example_free
  have upper3 := copies_le_paths exampleBase 1 3 example_free
  rw [example_paths.1, card_singleton] at upper7
  rw [example_paths.2] at upper3
  have two : ({(4,0),(5,7)} : Finset (Fin 8 × Fin 8)).card = 2 := by decide
  rw [two] at upper3
  let u : (cycleGraph 4).Copy (exampleBase ⊔ edge 1 7) :=
    fromList ![1,5,2,7] (by decide) (by simp only [sup_adj, edge_adj]; decide +kernel)
  have pos := copyCount_pos.mpr (show (cycleGraph 4) ⊑ (exampleBase ⊔ edge 1 7) from ⟨u⟩)
  refine ⟨by omega, le_antisymm upper3 ?_⟩
  let v : (cycleGraph 4).Copy (exampleBase ⊔ edge 1 3) :=
    fromList ![1,4,0,3] (by decide) (by simp only [sup_adj, edge_adj]; decide +kernel)
  let w : (cycleGraph 4).Copy (exampleBase ⊔ edge 1 3) :=
    fromList ![1,5,7,3] (by decide) (by simp only [sup_adj, edge_adj]; decide +kernel)
  have hne : v.toSubgraph ≠ w.toSubgraph := by
    intro h
    have hv : (4 : Fin 8) ∈ v.toSubgraph.verts := ⟨1, trivial, rfl⟩
    rw [h] at hv
    obtain ⟨i,_,hi⟩ := hv
    have absent : ∀ j : Fin 4, (![1,5,7,3] j : Fin 8) ≠ 4 := by decide
    exact absent i hi
  exact two_copies_of_distinct v w hne

theorem example_energies :
    energy (exampleBase ⊔ edge 1 7) = 74 ∧ energy (exampleBase ⊔ edge 1 3) = 72 := by
  let d (v : Fin 8) := (univ.filter fun w => exampleBase.Adj v w).card
  have hd (v : Fin 8) : degreeAt exampleBase v = d v := by
    have he : exampleBase.neighborSet v =
        ((univ.filter fun w => exampleBase.Adj v w : Finset (Fin 8)) : Set (Fin 8)) := by
      ext w
      simp
    exact (congrArg Set.ncard he).trans (Set.ncard_coe_finset _)
  have hbase : energy exampleBase = 62 := by
    unfold energy
    simp_rw [hd]
    decide +kernel
  rw [energy_add_edge exampleBase (by decide : (1 : Fin 8) ≠ 7) (by decide +kernel),
    energy_add_edge exampleBase (by decide : (1 : Fin 8) ≠ 3) (by decide +kernel), hbase]
  simp only [← degreeAt_eq, hd]
  decide +kernel

#print axioms energy_add_edge
#print axioms exists_minimal
#print axioms minimal_of_counterexample
#print axioms cheaper_pair_forces_two
#print axioms copies_le_paths
#print axioms cheaper_pair_forces_two_paths
#print axioms obstruction_of_counterexample
#print axioms example_free
#print axioms example_paths
#print axioms example_swap
#print axioms example_energies
end Erdos60DegreeExchange
