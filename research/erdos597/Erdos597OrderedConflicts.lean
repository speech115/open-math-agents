import Mathlib
import FormalConjectures.ErdosProblems.«597»

/-!
# Martin’s axiom and the Baumgartner variant of Erdős 597

In the finite-condition coloring argument for Erdős 597, two incompatible
conditions have an edge between two specified coordinates of their disjoint
petals. The coordinate pair is a finite color. A monochromatic rectangle of
order type omega followed by omega gives an injective blue biclique, even
when the witnessing coordinates happen to be the same coordinate.

For omega-one the rectangle principle follows from a free ultrafilter on
the natural numbers and a direct finite-pattern argument. A countable
vertex coloring of omega-one squared has a class of full order type.
The finite proper coloring poset is ccc for every graph omitting a countable
biclique. Martin’s axiom for aleph-one dense sets therefore makes such a graph
on omega-one squared countably chromatic. This gives the positive relation
opposite to the unconditional negative relation in the upstream target.

The proof uses the upstream definition of the relation. MartinAlephOne is a
hypothesis of the last theorem. The relative consistency of Martin’s axiom
with a continuum larger than aleph-one is external to this formalization:
Solovay and Tennenbaum, Annals of Mathematics 94 (1971), pp. 201–245,
https://doi.org/10.2307/1970860.
-/

namespace Erdos597OrderedConflicts
open SimpleGraph

/-- The indices in the first block all precede those in the second block. -/
def OrderedRectangles (I C : Type*) [LT I] : Prop :=
  ∀ color : I → I → C, ∃ a b : ℕ → I,
    Function.Injective a ∧ Function.Injective b ∧
      ∀ i j, a i < b j ∧ color (a i) (b j) = color (a 0) (b 0)

/-- For the conclusion the two sequences need only be injective and ordered
across the cut. Coordinates across all tuples are indexed by disjoint rows. -/
theorem biclique_of_conflicts {I V : Type*} [Preorder I] (G : SimpleGraph V) {k : ℕ}
    (blocks : OrderedRectangles I (Fin k × Fin k)) (hk : 0 < k)
    (v : I → Fin k → V) (rows : ∀ {a b i j}, v a i = v b j → a = b)
    (conflict : ∀ a b : I, a < b → ∃ i j, G.Adj (v a i) (v b j)) :
    ∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b) := by
  classical
  let d : Fin k := ⟨0,hk⟩
  let color (a b : I) : Fin k × Fin k :=
    if h : a < b then ((conflict a b h).choose,(conflict a b h).choose_spec.choose) else (d,d)
  have hit (a b : I) (h : a < b) :
      G.Adj (v a (color a b).1) (v b (color a b).2) := by
    simpa only [color,dif_pos h] using (conflict a b h).choose_spec.choose_spec
  obtain ⟨a,b,ha,hb,hab⟩ := blocks color
  let ij := color (a 0) (b 0)
  let left (i : ℕ) := v (a i) ij.1
  let right (j : ℕ) := v (b j) ij.2
  have adj (i j : ℕ) : G.Adj (left i) (right j) := by
    have h := hit (a i) (b j) (hab i j).1
    rw [(hab i j).2] at h
    exact h
  refine ⟨Sum.elim left right,?_,?_⟩
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (ha (rows h))
      | inr j => exact ((adj i j).ne h).elim
    | inr i =>
      cases y with
      | inl j => exact ((adj j i).ne h.symm).elim
      | inr j => exact congrArg Sum.inr (hb (rows h))
  · rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact adj i j
    · exact (adj j i).symm
    · simp [completeBipartiteGraph] at h

/-- A collection of vertex/color assignments is a partial proper coloring
when it is single-valued and adjacent vertices receive distinct colors. -/
def Valid {V : Type*} (G : SimpleGraph V) (A : Set (V × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, (p.1 = q.1 → p.2 = q.2) ∧ (G.Adj p.1 q.1 → p.2 ≠ q.2)

private theorem union_valid {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (R : Set (V × ℕ)) (u v : Fin k → V × ℕ)
    (hu : Valid G (R ∪ Set.range u)) (hv : Valid G (R ∪ Set.range v))
    (rows : ∀ i j, (u i).1 ≠ (v j).1) (cross : ∀ i j, ¬G.Adj (u i).1 (v j).1) :
    Valid G ((R ∪ Set.range u) ∪ (R ∪ Set.range v)) := by
  have pair (i j : Fin k) :
      ((u i).1 = (v j).1 → (u i).2 = (v j).2) ∧
      (G.Adj (u i).1 (v j).1 → (u i).2 ≠ (v j).2) :=
    ⟨fun h => (rows i j h).elim,fun h => (cross i j h).elim⟩
  intro p hp q hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hu p hp q hq
  · rcases hp with hp | ⟨i,rfl⟩
    · exact hv p (.inl hp) q hq
    rcases hq with hq | ⟨j,rfl⟩
    · exact hu _ (.inr ⟨i,rfl⟩) q (.inl hq)
    exact pair i j
  · rcases hp with hp | ⟨j,rfl⟩
    · exact hu p (.inl hp) q hq
    rcases hq with hq | ⟨i,rfl⟩
    · exact hv _ (.inr ⟨j,rfl⟩) q (.inl hq)
    exact ⟨fun h => ((pair i j).1 h.symm).symm,fun h => ((pair i j).2 h.symm).symm⟩
  · exact hv p hp q hq

/-- After passing to a delta-system with a common root of assignments and
disjoint petals of fixed positive size, the absence of a blue countable
biclique gives two conditions whose union is already a proper coloring. -/
theorem compatible_petals {I V : Type*} [Preorder I] (G : SimpleGraph V) {k : ℕ}
    (blocks : OrderedRectangles I (Fin k × Fin k)) (hk : 0 < k)
    (R : Set (V × ℕ)) (p : I → Fin k → V × ℕ)
    (rows : ∀ {a b i j}, (p a i).1 = (p b j).1 → a = b)
    (proper : ∀ a, Valid G (R ∪ Set.range (p a)))
    (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b)) :
    ∃ a b : I, a < b ∧ Valid G ((R ∪ Set.range (p a)) ∪ (R ∪ Set.range (p b))) := by
  by_contra! bad
  apply free
  apply biclique_of_conflicts G blocks hk (fun a i => (p a i).1) rows
  intro a b hab
  by_contra! cross
  exact bad a b hab (union_valid G R (p a) (p b) (proper a) (proper b)
    (fun _ _ h => hab.ne (rows h)) cross)

open Filter Set
open scoped Classical Cardinal Ordinal

/-- In an uncountable family of columns, some column agrees with infinitely
many others on every finite set of rows. There are only countably many
finite patterns, so their finite fibers cannot cover all columns. -/
private theorem recurrent_column {J C : Type} [Uncountable J] [Finite C] (f : ℕ → J → C) :
    ∃ t : J, ∀ A : Finset ℕ, {b : J | ∀ n ∈ A, f n b = f n t}.Infinite := by
  classical
  let Pattern := Σ A : Finset ℕ, A → C
  let fiber (p : Pattern) : Set J := {b | ∀ i : p.1, f i b = p.2 i}
  let bad (p : Pattern) : Set J := if (fiber p).Finite then fiber p else ∅
  have hc : (⋃ p, bad p).Countable := by
    apply countable_iUnion
    intro p
    dsimp only [bad]
    split_ifs with h
    · exact h.countable
    · exact countable_empty
  have hex : ∃ t : J, t ∉ ⋃ p, bad p := by
    by_contra! h
    exact not_countable_univ (hc.mono (fun t _ => h t))
  obtain ⟨t,ht⟩ := hex
  refine ⟨t,fun A hfin => ?_⟩
  let p : Pattern := ⟨A,fun i => f i t⟩
  have eqfiber : fiber p = {b : J | ∀ n ∈ A, f n b = f n t} := by
    ext b
    change (∀ i : A, f i b = f i t) ↔ _
    simp
  apply ht
  apply mem_iUnion.mpr
  refine ⟨p,?_⟩
  simp only [bad,if_pos (eqfiber ▸ hfin),eqfiber,mem_ofPred_eq,implies_true]

/-- Every finite coloring of a countable by uncountable matrix admits an
infinite monochromatic rectangle. This is a statement in ordinary
classical mathematics, with no partition-relation hypothesis. -/
theorem countable_rectangle {J C : Type} [Uncountable J] [Finite C] (f : ℕ → J → C) :
    ∃ a : ℕ → ℕ, ∃ b : ℕ → J, ∃ c : C, Function.Injective a ∧ Function.Injective b ∧
      ∀ i j, f (a i) (b j) = c := by
  classical
  let U := hyperfilter ℕ
  have column (j : J) : ∃ c : C, ∀ᶠ i in U.toFilter, f i j = c := by
    obtain ⟨c,hc⟩ := (U.map (fun i => f i j)).eq_pure_of_finite
    refine ⟨c,?_⟩
    have h : {c} ∈ U.map (fun i => f i j) := hc ▸ Ultrafilter.mem_pure.mpr (mem_singleton c)
    exact Ultrafilter.mem_map.mp h
  choose color large using column
  obtain ⟨c,hc⟩ := Cardinal.exists_uncountable_fiber color
    ((Cardinal.mk_le_aleph0 (α := C)).trans_lt (Cardinal.aleph0_lt_mk (α := J)))
  let B := color ⁻¹' ({c} : Set C)
  have : Uncountable B := hc
  let g (i : ℕ) (b : B) := f i b
  have typical (b : B) : ∀ᶠ i in U.toFilter, g i b = c := by
    have he : color b.val = c := b.property
    exact he ▸ large b.val
  obtain ⟨pivot,recur⟩ := recurrent_column g
  let P (p : ℕ × B) := g p.1 pivot = c ∧ g p.1 p.2 = c
  let R (p q : ℕ × B) := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ g p.1 q.2 = c ∧ g q.1 p.2 = c
  have extend (s : Finset (ℕ × B)) (hs : ∀ p ∈ s, P p) : ∃ q, P q ∧ ∀ p ∈ s, R p q := by
    let A := s.image Prod.fst
    let T := s.image Prod.snd
    obtain ⟨b,hb,hfresh⟩ := (recur A).exists_notMem_finset T
    have all := (eventually_all_finset (insert pivot (insert b T))).mpr (fun z _ => typical z)
    have avoid : ∀ᶠ i in U.toFilter, i ∉ A :=
      Filter.compl_mem_hyperfilter_of_finite A.finite_toSet
    obtain ⟨i,hi,havoid⟩ := (all.and avoid).exists
    refine ⟨(i,b),⟨hi _ (by simp),hi _ (by simp)⟩,?_⟩
    intro p hp
    have hA := Finset.mem_image_of_mem Prod.fst hp
    have hT := Finset.mem_image_of_mem Prod.snd hp
    exact ⟨fun h => havoid ((show p.1 = i from h) ▸ hA),fun h => hfresh ((show p.2 = b from h) ▸ hT),
      (hb _ hA).trans (hs p hp).1,hi _ (by simp [T,hT])⟩
  obtain ⟨p,hp,hr⟩ := exists_seq_of_forall_finset_exists P R extend
  refine ⟨fun n => (p n).1,fun n => (p n).2.val,c,?_,?_,?_⟩
  · intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((hr i j hlt).1 h).elim
    · exact he
    · exact ((hr j i hgt).1 h.symm).elim
  · intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((hr i j hlt).2.1 (Subtype.ext h)).elim
    · exact he
    · exact ((hr j i hgt).2.1 (Subtype.ext h.symm)).elim
  · intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hr i j hlt).2.2.1
    · exact (hp i).2
    · exact (hr j i hgt).2.2.2

open Ordinal Cardinal

/-- The first omega rows, followed by an uncountable tail, supply the
ordered rectangle required for the finite coloring conditions on omega-one. -/
theorem omega_one_rectangles (C : Type) [Finite C] : OrderedRectangles ((ω_ 1 : Ordinal.{0}).ToType) C := by
  have : Uncountable (ω_ 1 : Ordinal.{0}).ToType := Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let l (n : ℕ) : (ω_ 1 : Ordinal.{0}).ToType := ToType.mk ⟨n,(natCast_lt_omega0 n).trans omega0_lt_omega_one⟩
  let r (j : (ω_ 1 : Ordinal.{0}).ToType) : (ω_ 1 : Ordinal.{0}).ToType := ToType.mk
    ⟨ω + j.toOrd.val,by
      change (ω : Ordinal.{0}) + j.toOrd.val < ω_ 1
      apply isPrincipal_add_omega 1
      · exact omega0_lt_omega_one
      · exact j.toOrd.property⟩
  have hl : Function.Injective l := by
    intro i j h
    have hval := congrArg Subtype.val (ToType.mk.injective h)
    change (i : Ordinal.{0}) = (j : Ordinal.{0}) at hval
    exact_mod_cast hval
  have hr : Function.Injective r := by
    intro i j h
    have hval := congrArg Subtype.val (ToType.mk.injective h)
    exact ToType.mk.symm.injective (Subtype.ext (add_left_cancel hval))
  have ordered (i : ℕ) (j : (ω_ 1 : Ordinal.{0}).ToType) : l i < r j := by
    apply ToType.mk.strictMono
    exact (natCast_lt_omega0 i).trans_le (le_self_add)
  intro f
  obtain ⟨a,b,c,ha,hb,h⟩ := countable_rectangle (fun i j => f (l i) (r j))
  exact ⟨l ∘ a,r ∘ b,hl.comp ha,hr.comp hb,
    fun i j => ⟨ordered _ _,(h i j).trans (h 0 0).symm⟩⟩

private abbrev W := (ω_ 1 : Ordinal.{0}).ToType
private abbrev Square := ((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType

/-- A countable coloring of omega-one has a color class of full order type. -/
private theorem monochrome_row (f : W → ℕ) :
    ∃ c : ℕ, ∃ g : W → W, StrictMono g ∧ ∀ x, f (g x) = c := by
  have : Uncountable W := Cardinal.aleph0_lt_mk_iff.mp (by simp [W])
  obtain ⟨c,hc⟩ := Cardinal.exists_uncountable_fiber f
    ((Cardinal.mk_le_aleph0 (α := ℕ)).trans_lt (Cardinal.aleph0_lt_mk (α := W)))
  let B := f ⁻¹' ({c} : Set ℕ)
  have hcard : ℵ₁ ≤ Cardinal.mk B := Cardinal.aleph_one_le_iff.mpr (Cardinal.aleph0_lt_mk_iff.mpr hc)
  have hord : typeLT W ≤ typeLT B := by
    change typeLT (ω_ 1 : Ordinal.{0}).ToType ≤ _
    exact (type_toType _).trans_le ((Cardinal.ord_aleph 1).symm.trans_le
      ((Cardinal.ord_le_ord.mpr hcard).trans (Cardinal.ord_le_type _)))
  obtain ⟨e⟩ := type_le_iff'.mp hord
  exact ⟨c,fun i => (e i).val,fun _ _ h => e.map_rel_iff.mpr h,fun i => (e i).property⟩

/-- Applying the uncountable pigeonhole principle within each row and
then to the row colors produces a monochromatic copy of the entire
lexicographic square, even with countably many colors. -/
theorem monochrome_square (color : Square → ℕ) :
    ∃ c : ℕ, ∃ g : Square → Square, StrictMono g ∧ ∀ x, color (g x) = c := by
  classical
  have htype : typeLT (W ×ₗ W) = typeLT Square := by
    change type (Prod.Lex (· < · : W → W → Prop) (· < · : W → W → Prop)) = _
    rw [type_prod_lex]
    simp [W,Square,pow_two]
  obtain ⟨e⟩ := type_eq.mp htype
  choose shade g hg hgColor using fun i : W => monochrome_row (fun j => color (e (toLex (i,j))))
  obtain ⟨c,r,hr,hrColor⟩ := monochrome_row shade
  let lift (x : W ×ₗ W) : W ×ₗ W :=
    toLex (r (ofLex x).1,g (r (ofLex x).1) (ofLex x).2)
  have hlift : StrictMono lift := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he,h⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (hr h))
    · change i = i' at he
      subst i'
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hg (r i) h⟩)
  refine ⟨c,fun x => e (lift (e.symm x)),?_,?_⟩
  · exact fun _ _ h => e.map_rel_iff.mpr (hlift (e.symm.map_rel_iff.mpr h))
  · intro x
    exact (hgColor _ _).trans (hrColor _)

/-- In the exact ambient order of problem 597, a proper countable coloring
of the blue edges gives a red clique of any prescribed order type up to
omega-one squared. -/
theorem red_of_countable_coloring (red blue : SimpleGraph Square) (hcomp : IsCompl red blue)
    (f : Square → ℕ) (hf : ∀ {x y}, blue.Adj x y → f x ≠ f y)
    (β : Ordinal.{0}) (hβ : β ≤ (ω_ 1)^ (2 : ℕ)) :
    ∃ s, red.IsClique s ∧ typeLT s = β := by
  obtain ⟨_,g,hg,hcolor⟩ := monochrome_square f
  have ht : typeLT β.ToType ≤ typeLT Square := by simpa [Square] using hβ
  obtain ⟨e⟩ := type_le_iff'.mp ht
  let t (i : β.ToType) := g (e i)
  have hm : StrictMono t := fun _ _ h => hg (e.map_rel_iff.mpr h)
  refine ⟨range t,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    rw [hcomp.eq_compl]
    exact ⟨hxy,fun h => hf h ((hcolor _).trans (hcolor _).symm)⟩
  · let iso : (· < · : β.ToType → β.ToType → Prop) ≃r (· < · : range t → range t → Prop) :=
      { toEquiv := Equiv.ofInjective t hm.injective, map_rel_iff' := by intro i j; exact hm.lt_iff_lt }
    exact (type_eq.mpr ⟨iso⟩).symm.trans (type_toType β)

/-- The target's negative relation forces a blue graph with no countable
biclique and no proper countable coloring. Its red complement misses the
exact order type requested by the pinned upstream definition. -/
theorem necessary_witness (h : ¬ Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ))
    ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ)) :
    ∃ red blue : SimpleGraph Square, IsCompl red blue ∧
      (¬∃ f : ℕ ⊕ ℕ → Square, Function.Injective f ∧
        ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → blue.Adj (f a) (f b)) ∧
      (¬∃ s, red.IsClique s ∧ typeLT s = (ω_ 1) * ω) ∧ IsEmpty (blue.Coloring ℕ) := by
  classical
  unfold Erdos597.OrdinalGraphRamsey at h
  simp only [not_forall,not_or] at h
  obtain ⟨red,blue,hcomp,hnred,hnblue⟩ := h
  refine ⟨red,blue,hcomp,hnblue,hnred,⟨fun col => hnred ?_⟩⟩
  apply red_of_countable_coloring red blue hcomp col (fun h => col.map_adj h)
  simpa only [pow_two] using
    (mul_le_mul_right omega0_lt_omega_one.le (ω_ 1 : Ordinal.{0}))

private theorem omega_one_embeds (A : Type) [Uncountable A] : Nonempty (W ↪ A) := by
  apply (Cardinal.le_def W A).mp
  simp only [W,Cardinal.mk_toType,Ordinal.card_omega]
  exact Cardinal.aleph_one_le_iff.mpr (Cardinal.aleph0_lt_mk (α := A))

/-- Thin one coordinate to a constant or one-to-one function on omega-one. -/
private theorem thin_coordinate {V : Type} (f : W → V) :
    ∃ s : W → W, Function.Injective s ∧
      ((∃ v, ∀ i, f (s i) = v) ∨ Function.Injective (f ∘ s)) := by
  classical
  by_cases h : Uncountable (range f)
  · have : Uncountable (range f) := h
    obtain ⟨e⟩ := omega_one_embeds (range f)
    choose s hs using fun i : W => (e i).property
    have inj : Function.Injective (f ∘ s) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact (hs i).symm.trans (hij.trans (hs j))
    exact ⟨s,fun _ _ he => inj (congrArg f he),.inr inj⟩
  · have : Countable (range f) := not_uncountable_iff.mp h
    have : Uncountable W := Cardinal.aleph0_lt_mk_iff.mp (by simp [W])
    let toRange := Set.rangeFactorization f
    obtain ⟨v,hv⟩ := Cardinal.exists_uncountable_fiber toRange
      ((Cardinal.mk_le_aleph0 (α := range f)).trans_lt (Cardinal.aleph0_lt_mk (α := W)))
    have : Uncountable (toRange ⁻¹' {v}) := hv
    obtain ⟨e⟩ := omega_one_embeds (toRange ⁻¹' {v})
    exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,.inl
      ⟨v.val,fun i => congrArg Subtype.val (show toRange (e i).val = v from (e i).property)⟩⟩

/-- Simultaneously normalize all vertex coordinates of fixed-length finite
conditions. Constant coordinates can be checked inside each condition.
An injective coordinate gives infinitely many different vertices on a
monochromatic rectangle. -/
theorem thin_coordinates {V : Type} (k : ℕ) (p : W → Fin k → V) :
    ∃ s : W → W, Function.Injective s ∧ ∀ t : Fin k,
      (∃ v, ∀ i, p (s i) t = v) ∨ Function.Injective (fun i => p (s i) t) := by
  induction k with
  | zero => exact ⟨id,Function.injective_id,fun t => Fin.elim0 t⟩
  | succ k ih =>
    obtain ⟨a,ha,hrest⟩ := ih (fun i t => p i t.succ)
    obtain ⟨b,hb,hfirst⟩ := thin_coordinate (fun i => p (a i) 0)
    refine ⟨a ∘ b,ha.comp hb,Fin.cases hfirst ?_⟩
    intro t
    rcases hrest t with ⟨v,hv⟩ | hinj
    · exact .inl ⟨v,fun i => hv (b i)⟩
    · exact .inr (hinj.comp hb)

private abbrev Agree {V : Type} (G : SimpleGraph V) (p q : V × ℕ) :=
  (p.1 = q.1 → p.2 = q.2) ∧ (G.Adj p.1 q.1 → p.2 ≠ q.2)

private theorem valid_union_of_cross {V : Type} (G : SimpleGraph V) {A B : Set (V × ℕ)}
    (ha : Valid G A) (hb : Valid G B) (cross : ∀ p ∈ A, ∀ q ∈ B, Agree G p q) :
    Valid G (A ∪ B) := by
  intro p hp q hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact ha _ hp _ hq
  · exact cross _ hp _ hq
  · have h := cross _ hq _ hp
    exact ⟨fun he => (h.1 he.symm).symm,fun he => (h.2 he.symm).symm⟩
  · exact hb _ hp _ hq

private theorem copy_of_cross_edges {V : Type} (G : SimpleGraph V) (l r : ℕ → V)
    (hl : Function.Injective l) (hr : Function.Injective r) (h : ∀ i j, G.Adj (l i) (r j)) :
    ∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b) := by
  refine ⟨Sum.elim l r,?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hl he)
    · exact ((h i j).ne he).elim
    · exact ((h j i).ne he.symm).elim
    · exact congrArg Sum.inr (hr he)
  · rintro (i|i) (j|j) hab
    · simp [completeBipartiteGraph] at hab
    · exact h i j
    · exact (h j i).symm
    · simp [completeBipartiteGraph] at hab

private theorem compatible_normalized {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (p : W → Fin k → V × ℕ) (shade : Fin k → ℕ)
    (hshade : ∀ i t, (p i t).2 = shade t)
    (norm : ∀ t, (∃ v, ∀ i, (p i t).1 = v) ∨ Function.Injective (fun i => (p i t).1))
    (proper : ∀ i, Valid G (range (p i)))
    (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b)) :
    ∃ a b, a ≠ b ∧ Valid G (range (p a) ∪ range (p b)) := by
  classical
  by_contra! bad
  have clash (a b : W) (h : a < b) : ∃ u v, ¬Agree G (p a u) (p b v) := by
    by_contra! ok
    exact bad a b h.ne (valid_union_of_cross G (proper a) (proper b)
      (fun _ ⟨u,hu⟩ _ ⟨v,hv⟩ => hu ▸ hv ▸ ok u v))
  let color (a b : W) : Fin k × Fin k :=
    if h : a < b then ((clash a b h).choose,(clash a b h).choose_spec.choose) else (⟨0,hk⟩,⟨0,hk⟩)
  have hit (a b : W) (h : a < b) : ¬Agree G (p a (color a b).1) (p b (color a b).2) := by
    simpa only [color,dif_pos h] using (clash a b h).choose_spec.choose_spec
  obtain ⟨a,b,ha,hb,hrect⟩ := omega_one_rectangles _ color
  let u := (color (a 0) (b 0)).1
  let v := (color (a 0) (b 0)).2
  have failed (i j : ℕ) : ¬Agree G (p (a i) u) (p (b j) v) := by
    have h := hit _ _ (hrect i j).1
    rw [(hrect i j).2] at h
    exact h
  have inside (i : W) : Agree G (p i u) (p i v) := proper i _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rcases norm u with ⟨w,hw⟩ | hu
  · have he : p (a 0) u = p (b 0) u := Prod.ext ((hw _).trans (hw _).symm)
      ((hshade _ _).trans (hshade _ _).symm)
    exact failed 0 0 (he.symm ▸ inside (b 0))
  rcases norm v with ⟨w,hw⟩ | hv
  · have he : p (b 0) v = p (a 0) v := Prod.ext ((hw _).trans (hw _).symm)
      ((hshade _ _).trans (hshade _ _).symm)
    exact failed 0 0 (he.symm ▸ inside (a 0))
  by_cases he : shade u = shade v
  · apply free
    apply copy_of_cross_edges G (fun i => (p (a i) u).1) (fun j => (p (b j) v).1) (hu.comp ha) (hv.comp hb)
    intro i j
    by_contra hn
    exact failed i j ⟨fun _ => (hshade _ _).trans (he.trans (hshade _ _).symm),fun h => (hn h).elim⟩
  · have same (j : ℕ) : (p (a 0) u).1 = (p (b j) v).1 := by
      by_contra hn
      exact failed 0 j ⟨fun h => (hn h).elim,fun _ h => he ((hshade _ _).symm.trans (h.trans (hshade _ _)))⟩
    exact Nat.zero_ne_one (hb (hv ((same 0).symm.trans (same 1))))

/-- Every omega-one family of positive fixed-length finite proper colorings
of a countable-biclique-free graph contains two with a valid union, even
when the domains overlap. -/
theorem compatible_fixed_length {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (p : W → Fin k → V × ℕ) (proper : ∀ i, Valid G (range (p i)))
    (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b)) :
    ∃ a b, a ≠ b ∧ Valid G (range (p a) ∪ range (p b)) := by
  have : Uncountable W := Cardinal.aleph0_lt_mk_iff.mp (by simp [W])
  let colors (i : W) (t : Fin k) := (p i t).2
  obtain ⟨shade,hs⟩ := Cardinal.exists_uncountable_fiber colors
    ((Cardinal.mk_le_aleph0 (α := Fin k → ℕ)).trans_lt (Cardinal.aleph0_lt_mk (α := W)))
  have : Uncountable (colors ⁻¹' {shade}) := hs
  obtain ⟨e⟩ := omega_one_embeds (colors ⁻¹' {shade})
  let r (i : W) := (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  obtain ⟨s,hsi,hn⟩ := thin_coordinates k (fun i t => (p (r i) t).1)
  obtain ⟨a,b,hab,h⟩ := compatible_normalized G hk (fun i => p (r (s i))) shade
    (fun i t => congrFun (show colors (r (s i)) = shade from (e (s i)).property) t)
    hn (fun i => proper _) free
  exact ⟨r (s a),r (s b),fun he => hab (hsi (hr he)),h⟩

/-- Finite partial proper colorings, ordered by extension (stronger is
smaller). -/
abbrev Conditions {V : Type} (G : SimpleGraph V) :=
  OrderDual {s : Finset (V × ℕ) // Valid G (s : Set (V × ℕ))}

private theorem lower_of_union {V : Type} {G : SimpleGraph V} (a b : Conditions G)
    (h : Valid G ((a.val : Set _) ∪ (b.val : Set _))) :
    ∃ q : Conditions G, q ≤ a ∧ q ≤ b := by
  classical
  exact ⟨⟨a.val ∪ b.val,by simpa only [Finset.coe_union] using h⟩,
    Finset.subset_union_left,Finset.subset_union_right⟩

/-- The finite proper coloring poset of any graph omitting a countable
biclique satisfies the countable chain condition. -/
theorem coloring_ccc {V : Type} (G : SimpleGraph V)
    (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b))
    (p : W → Conditions G) :
    ∃ a b, a ≠ b ∧ ∃ q : Conditions G, q ≤ p a ∧ q ≤ p b := by
  classical
  obtain ⟨k,r,hr,hk⟩ := monochrome_row (fun i => (p i).val.card)
  by_cases hp : k = 0
  · have empty (i : W) : (p (r i)).val = ∅ := Finset.card_eq_zero.mp ((hk i).trans hp)
    have : Nontrivial W := by
      have : Uncountable W := Cardinal.aleph0_lt_mk_iff.mp (by simp [W])
      infer_instance
    obtain ⟨a,b,hab⟩ := exists_pair_ne W
    refine ⟨r a,r b,fun h => hab (hr.injective h),p (r a),le_rfl,?_⟩
    change (p (r b)).val ⊆ (p (r a)).val
    simp [empty]
  let e (i : W) : Fin k ≃ (p (r i)).val :=
    (Fintype.equivFinOfCardEq (by simpa using hk i)).symm
  let v (i : W) (j : Fin k) := (e i j).val
  have ran (i : W) : range (v i) = ((p (r i)).val : Set (V × ℕ)) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩; exact (e i j).property
    · intro hx; exact ⟨(e i).symm ⟨x,hx⟩,congrArg Subtype.val ((e i).apply_symm_apply _)⟩
  obtain ⟨a,b,hab,h⟩ := compatible_fixed_length G (Nat.pos_of_ne_zero hp) v
    (fun i => ran i ▸ (p (r i)).property) free
  rw [ran,ran] at h
  exact ⟨r a,r b,fun he => hab (hr.injective he),lower_of_union _ _ h⟩

/-- A standard dense-set formulation of Martin's axiom for aleph-one
dense sets in a nonempty ccc partial order. -/
def MartinAlephOne : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P],
    (∀ f : W → P, ∃ i j, i ≠ j ∧ ∃ r : P, r ≤ f i ∧ r ≤ f j) →
    ∀ D : W → Set P, (∀ i p, ∃ q ∈ D i, q ≤ p) →
      ∃ F : Order.PFilter P, ∀ i, ∃ p ∈ F, p ∈ D i

private theorem decide_vertex {V : Type} (G : SimpleGraph V) (x : V) (p : Conditions G) :
    ∃ q : Conditions G, (∃ n, (x,n) ∈ q.val) ∧ q ≤ p := by
  classical
  by_cases h : ∃ n, (x,n) ∈ p.val
  · exact ⟨p,h,le_rfl⟩
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (p.val.image Prod.snd)
  have cross (a : V × ℕ) (ha : a ∈ p.val) : Agree G a (x,n) := by
    constructor
    · intro he
      have eqv : a = (x,a.2) := Prod.ext he rfl
      exact (h ⟨a.2,eqv ▸ ha⟩).elim
    · intro _ he
      exact hn ((show a.2 = n from he) ▸ Finset.mem_image_of_mem Prod.snd ha)
  have single : Valid G {(x,n)} := by
    intro a ha b hb
    obtain rfl : a = (x,n) := ha
    obtain rfl : b = (x,n) := hb
    exact ⟨fun _ => rfl,fun hx => (G.loopless.irrefl _ hx).elim⟩
  have valid := valid_union_of_cross G p.property single
    (fun a ha b hb => (show b = (x,n) from hb) ▸ cross a ha)
  refine ⟨⟨insert (x,n) p.val,?_⟩,⟨n,Finset.mem_insert_self ..⟩,Finset.subset_insert ..⟩
  simpa only [Finset.coe_insert,Set.union_singleton] using valid

/-- Under Martin's axiom for aleph-one dense sets, omitting the countable
biclique implies countable chromaticity on any vertex set of size aleph-one. -/
theorem coloring_of_martin {V : Type} (ma : MartinAlephOne) (vertices : W ≃ V)
    (G : SimpleGraph V) (free : ¬∃ f : ℕ ⊕ ℕ → V, Function.Injective f ∧
      ∀ a b, (completeBipartiteGraph ℕ ℕ).Adj a b → G.Adj (f a) (f b)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  have : Nonempty (Conditions G) := ⟨⟨∅,by simp [Valid]⟩⟩
  let D (i : W) : Set (Conditions G) := {p | ∃ n, (vertices i,n) ∈ p.val}
  obtain ⟨F,hF⟩ := ma (Conditions G) (coloring_ccc G free) D (fun i => decide_vertex G (vertices i))
  have cover (v : V) : ∃ n : ℕ, ∃ p ∈ F, (v,n) ∈ p.val := by
    obtain ⟨p,hp,n,hn⟩ := hF (vertices.symm v)
    exact ⟨n,p,hp,by simpa using hn⟩
  choose f p hmem has using cover
  refine ⟨Coloring.mk f (fun {v w} h => ?_)⟩
  obtain ⟨q,_,hqv,hqw⟩ := F.directed (p v) (hmem v) (p w) (hmem w)
  exact (q.property _ (hqv (has v)) _ (hqw (has w))).2 h

/-- Martin's axiom for aleph-one dense sets implies the opposite of the
unconditional negative relation registered for the Baumgartner variant. -/
theorem ramsey_of_martin (ma : MartinAlephOne) :
    Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) := by
  by_contra h
  obtain ⟨_,blue,_,free,_,noColor⟩ := necessary_witness h
  have hc : Cardinal.mk W = Cardinal.mk Square := by
    simp [W,Square,pow_two,Ordinal.card_mul,Cardinal.mul_eq_self]
  obtain ⟨vertices⟩ := Cardinal.eq.mp hc
  obtain ⟨col⟩ := coloring_of_martin ma vertices blue free
  exact noColor.false col

/-- Check the type of the exact upstream declaration, including its negation. -/
theorem registered_target_fails_under_martin (ma : MartinAlephOne) :
    ¬ (type_of% @Erdos597.erdos_597.variants.baumgartner) :=
  fun target => target (ramsey_of_martin ma)

#print axioms registered_target_fails_under_martin
#print axioms ramsey_of_martin
#print axioms coloring_of_martin
#print axioms coloring_ccc
#print axioms compatible_fixed_length
#print axioms thin_coordinates
#print axioms necessary_witness
#print axioms red_of_countable_coloring
#print axioms monochrome_square
#print axioms omega_one_rectangles
#print axioms countable_rectangle
#print axioms biclique_of_conflicts
#print axioms compatible_petals
end Erdos597OrderedConflicts
