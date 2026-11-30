import FormalConjectures.ErdosProblems.«1035»
import Mathlib

/-! Sauer--Spencer switching for Erdős 1035.
The blue graph is forbidden; a packing places each red edge outside it. -/
namespace CubePacking
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable section
open scoped Classical

def clashes (R : SimpleGraph V) (B : SimpleGraph W) (f : V ≃ W) : Finset (V × V) :=
  univ.filter fun (i,j) => R.Adj i j ∧ B.Adj (f i) (f j)

def links (R T : SimpleGraph V) (x : V) : Finset V :=
  (R.neighborFinset x).biUnion (fun z => T.neighborFinset z)

private lemma mem_links (R T : SimpleGraph V) (x z : V) :
    z ∈ links R T x ↔ ∃ i, R.Adj x i ∧ T.Adj i z := by simp [links]

private lemma link_count (R T : SimpleGraph V) (x : V) (b : ℕ)
    (ht : ∀ i, T.degree i ≤ b) : (links R T x).card ≤ R.degree x*b := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ R.neighborFinset x, b := sum_le_sum (fun i _ => ht i)
    _ = _ := by simp

omit [Fintype W] in
/-- At a minimum-conflict placement every vertex except possibly the other
endpoint of a clash is reached by a red-blue or blue-red two-edge walk. -/
theorem switch_cover (R : SimpleGraph V) (B : SimpleGraph W) (f : V ≃ W)
    (hf : ∀ g : V ≃ W, (clashes R B f).card ≤ (clashes R B g).card)
    {x y : V} (hr : R.Adj x y) (hb : B.Adj (f x) (f y)) :
    let T := B.comap f
    ∀ w, w = y ∨ w ∈ links R T x ∨ w ∈ links T R x := by
  let T := B.comap f
  change ∀ w, w = y ∨ w ∈ links R T x ∨ w ∈ links T R x
  intro w
  by_contra! h
  obtain ⟨hwy,hA,hB⟩ := h
  have hxy : x ≠ y := hr.ne
  have A {z} (hz : R.Adj x z) : ¬ T.Adj w z :=
    fun hh => hA ((mem_links ..).mpr ⟨z,hz,hh.symm⟩)
  have D {z} (hz : R.Adj w z) : ¬ T.Adj x z :=
    fun hh => hB ((mem_links ..).mpr ⟨z,hh,hz.symm⟩)
  let sw := Equiv.swap x w
  let g := sw.trans f
  have reduce {i j : V} (rij : R.Adj i j) (bij : T.Adj (sw i) (sw j)) :
      T.Adj i j := by
    have fixed (z : V) (hx : z ≠ x) (hw : z ≠ w) : sw z = z :=
      Equiv.swap_apply_of_ne_of_ne hx hw
    have sx : sw x = w := Equiv.swap_apply_left ..
    have sw' : sw w = x := Equiv.swap_apply_right ..
    rcases eq_or_ne i x with rfl|ix
    · rw [sx] at bij
      rcases eq_or_ne j w with rfl|jw
      · rw [sw'] at bij; exact bij.symm
      · rw [fixed j rij.ne.symm jw] at bij; exact (A rij bij).elim
    rcases eq_or_ne i w with rfl|iw
    · rw [sw'] at bij
      rcases eq_or_ne j x with rfl|jx
      · rw [sx] at bij; exact bij.symm
      · rw [fixed j jx rij.ne.symm] at bij; exact (D rij bij).elim
    rw [fixed i ix iw] at bij
    rcases eq_or_ne j x with rfl|jx
    · rw [sx] at bij; exact (A rij.symm bij.symm).elim
    rcases eq_or_ne j w with rfl|jw
    · rw [sw'] at bij; exact (D rij.symm bij.symm).elim
    rwa [fixed j jx jw] at bij
  have sub : clashes R B g ⊆ clashes R B f := by
    rintro ⟨i,j⟩ h
    obtain ⟨_,hr,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _, hr,reduce hr hb⟩
  have old : (x,y) ∈ clashes R B f := mem_filter.mpr ⟨mem_univ _, hr,hb⟩
  have gone : (x,y) ∉ clashes R B g := by
    intro hh
    have hg := (mem_filter.mp hh).2.2
    change B.Adj (f (Equiv.swap x w x)) (f (Equiv.swap x w y)) at hg
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hxy.symm hwy.symm] at hg
    exact A hr hg
  exact (hf g).not_gt (card_lt_card (lt_of_le_of_ne sub (fun he => gone (he ▸ old))))

/-- The strict-degree-product packing bound. -/
theorem pack (R : SimpleGraph V) (B : SimpleGraph W) (e : V ≃ W) {d b : ℕ}
    (hR : ∀ v, R.degree v ≤ d) (hB : ∀ v, B.degree v ≤ b)
    (hN : 2*d*b < Fintype.card V) :
    ∃ f : V ≃ W, ∀ v w, R.Adj v w → ¬B.Adj (f v) (f w) := by
  obtain ⟨f,_,hf⟩ := exists_min_image (univ : Finset (V ≃ W)) (fun g => (clashes R B g).card) ⟨e,mem_univ _⟩
  refine ⟨f,fun x y hr hb => ?_⟩
  let T := B.comap f
  have hT (v : V) : T.degree v ≤ b := by
    have iso : T ≃g B := { toEquiv := f, map_rel_iff' := Iff.rfl }
    simpa only [iso.degree_eq] using hB (iso v)
  let A := links R T x
  let D := links T R x
  have hA : A.card ≤ d*b := (link_count R T x b hT).trans (Nat.mul_le_mul_right b (hR x))
  have hD : D.card ≤ b*d := (link_count T R x d hR).trans (Nat.mul_le_mul_right d (hT x))
  have hxA : x ∈ A := (mem_links ..).mpr ⟨y,hr,hb.symm⟩
  have hxD : x ∈ D := (mem_links ..).mpr ⟨y,hb,hr.symm⟩
  have hx : 0 < (A∩D).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxA,hxD⟩⟩
  have full : univ ⊆ insert y (A∪D) := by
    intro w _
    simpa only [mem_insert,mem_union] using switch_cover R B f (fun g => hf g (mem_univ _)) hr hb w
  have hs := card_le_card full
  rw [card_univ] at hs
  have := card_union_add_card_inter A D
  have := card_insert_le y (A∪D)
  rw [Nat.mul_comm b d] at hD
  rw [Nat.mul_assoc] at hN
  omega

private lemma cube_degree (n : ℕ) (x : Fin n → Bool) : (hypercube n).degree x ≤ n := by
  let flip (i : Fin n) := Function.update x i (!(x i))
  have sub : (hypercube n).neighborFinset x ⊆ univ.image flip := by
    intro y hy
    have adj := ((hypercube n).mem_neighborFinset x y).mp hy
    obtain ⟨i,hi⟩ := card_eq_one.mp adj
    have hxy (j : Fin n) : x j ≠ y j ↔ j=i := by
      have hh := Finset.ext_iff.mp hi j
      simpa using hh
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      have h := (hxy i).mpr rfl
      simp only [flip,Function.update_self]
      have flip_ne : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
      exact flip_ne _ _ h
    · simpa [flip,Function.update_of_ne hj] using not_not.mp (mt (hxy j).mp hj)
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

private lemma degree_nat {U : Type*} (R : SimpleGraph U) (x : U) [Fintype (R.neighborSet x)] :
    R.degree x = Nat.card (R.neighborSet x) :=
  (R.card_neighborSet_eq_degree x).symm.trans Nat.card_eq_fintype_card.symm

/-- Packing in the complement gives a non-induced copy in the host. -/
theorem contained_of_pack_compl (R : SimpleGraph V) (G : SimpleGraph W) (e : V ≃ W)
    {d b : ℕ} (hR : ∀ v, R.degree v ≤ d) (hB : ∀ v, (Gᶜ).degree v ≤ b)
    (hN : 2*d*b < Fintype.card V) : R.IsContained G := by
  obtain ⟨f,hf⟩ := pack R Gᶜ e hR (b := b) (by
    intro v
    simpa only [degree_nat] using hB v) hN
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding,?_⟩
  intro v w hvw
  by_contra h
  exact hf v w hvw ⟨f.injective.ne hvw.ne,h⟩

/-- A host of order 2^n contains the spanning cube under the strict product bound. -/
theorem cube_of_degree_product (n b : ℕ) (G : SimpleGraph W) (order : Fintype.card W = 2^n)
    (hG : ∀ v, (Gᶜ).degree v ≤ b) (hN : 2*n*b < 2^n) : (hypercube n).IsContained G := by
  have cardV : Fintype.card (Fin n → Bool) = 2^n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  let e := Fintype.equivOfCardEq (cardV.trans order.symm)
  apply contained_of_pack_compl (hypercube n) G e (d := n) (b := b)
  · intro x
    simpa only [degree_nat] using cube_degree n x
  · exact hG
  · rwa [cardV]

#print axioms switch_cover
#print axioms pack
#print axioms cube_of_degree_product

abbrev Space (n : ℕ) := Fin n → ZMod 2

/-- Each translation by a safe direction uses only edges of G. -/
def directions {U : Type*} [Sub U] (G : SimpleGraph U) : Set U :=
  {d | ∀ x y : U, y - x = d → G.Adj x y}

theorem cube_of_spanning_directions {n : ℕ} (G : SimpleGraph (Space n))
    (h : ⊤ ≤ Submodule.span (ZMod 2) (directions G)) : (hypercube n).IsContained G := by
  let b₀ := Module.Basis.ofSpan h
  let e := b₀.indexEquiv (Pi.basisFun (ZMod 2) (Fin n))
  let b := b₀.reindex e
  have good (i : Fin n) : b i ∈ directions G :=
    Module.Basis.ofSpan_subset h ⟨e.symm i, (b₀.reindex_apply e i).symm⟩
  let bit : Bool ≃ ZMod 2 := Fintype.equivOfCardEq (by decide)
  let bits : (Fin n → Bool) ≃ Space n := Equiv.piCongrRight (fun _ => bit)
  let f := bits.trans b.equivFun.symm.toEquiv
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding,?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ((hypercube_adj).mp hxy)
  have diff (j : Fin n) : x j ≠ y j ↔ j=i := by
    simpa using Finset.ext_iff.mp hi j
  apply good i (f x) (f y)
  apply b.equivFun.injective
  rw [map_sub]
  change b.equivFun (b.equivFun.symm (bits y)) - b.equivFun (b.equivFun.symm (bits x)) = _
  simp only [LinearEquiv.apply_symm_apply]
  funext j
  change bit (y j) - bit (x j) = b.equivFun (b i) j
  rw [Module.Basis.equivFun_self]
  by_cases hj : i=j
  · subst j
    have one : ∀ a c : ZMod 2, a ≠ c → a-c=1 := by decide
    simpa using one _ _ (bit.injective.ne ((diff i).mpr rfl).symm)
  · have he : x j = y j := not_not.mp (mt (diff j).mp (Ne.symm hj))
    simp [he,hj]

/-- Half the group elements as safe directions suffice, including the endpoint. -/
theorem cube_of_half_directions {n : ℕ} (G : SimpleGraph (Space n))
    (h : 2^n ≤ 2*(directions G).toFinset.card) : (hypercube n).IsContained G := by
  apply cube_of_spanning_directions
  let S := Submodule.span (ZMod 2) (directions G)
  change ⊤ ≤ S
  by_contra hn
  have hp : S ≠ ⊤ := fun he => hn he.ge
  have hr : Module.finrank (ZMod 2) S < n := by
    simpa [Space,Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt hp
  have hcard : Fintype.card S = 2 ^ Module.finrank (ZMod 2) S := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have h0 : (0 : Space n) ∉ (directions G).toFinset := by
    intro hh
    have hz : (0 : Space n) ∈ directions G := Set.mem_toFinset.mp hh
    exact G.loopless.irrefl 0 (hz 0 0 (sub_self 0))
  have inc : insert 0 (directions G).toFinset ⊆ (S : Set (Space n)).toFinset := by
    intro v hv
    apply Set.mem_toFinset.mpr
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact S.zero_mem
    · exact Submodule.subset_span (Set.mem_toFinset.mp hv)
  have count := Finset.card_le_card inc
  have sc : (S : Set (Space n)).toFinset.card = Fintype.card S := Set.toFinset_card _
  rw [Finset.card_insert_of_notMem h0, sc, hcard] at count
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hr)
  rw [pow_succ] at pw
  omega

/-- In a translation-invariant host, the neighbors of zero are safe directions. -/
theorem cube_of_translation_invariant {n : ℕ} (G : SimpleGraph (Space n))
    (translate : ∀ x y, G.Adj 0 (y-x) → G.Adj x y)
    (degree : 2^n ≤ 2*G.degree 0) : (hypercube n).IsContained G := by
  apply cube_of_half_directions
  have inc : G.neighborFinset 0 ⊆ (directions G).toFinset := by
    intro v hv
    apply Set.mem_toFinset.mpr
    intro x y he
    exact translate x y (he.symm ▸ ((G.mem_neighborFinset 0 v).mp hv))
  exact degree.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card inc))

#print axioms cube_of_spanning_directions
#print axioms cube_of_half_directions
#print axioms cube_of_translation_invariant

/- A fixed labeling can have no safe direction even at complement degree two.
On pairs of m-bit vectors the rotation (a,b) ↦ (b,a+b) cycles the three
nonzero points on each of its nontrivial orbits. Delete the resulting triangles. -/
private abbrev PairSpace (m : ℕ) := Space m × Space m

private def rotate {m : ℕ} (p : PairSpace m) : PairSpace m := (p.2, p.1+p.2)

private lemma rotate_twice {m : ℕ} (p : PairSpace m) :
    rotate (rotate p) = (p.1+p.2,p.1) := by
  apply Prod.ext
  · rfl
  · funext i
    exact (by decide : ∀ a b : ZMod 2, b+(a+b)=a) (p.1 i) (p.2 i)

private lemma rotate_thrice {m : ℕ} (p : PairSpace m) :
    rotate (rotate (rotate p)) = p := by
  rw [rotate_twice p]
  apply Prod.ext
  · rfl
  · funext i
    exact (by decide : ∀ a b : ZMod 2, (a+b)+a=b) (p.1 i) (p.2 i)

private lemma rotate_difference {m : ℕ} (p : PairSpace m) :
    rotate (rotate p) - rotate p = p := by
  rw [rotate_twice]
  apply Prod.ext <;> funext i
  · exact add_sub_cancel_right (p.1 i) (p.2 i)
  · exact (by decide : ∀ a b : ZMod 2, a-(a+b)=b) (p.1 i) (p.2 i)

def triangleDeleted (m : ℕ) : SimpleGraph (Space m × Space m) where
  Adj x y := x ≠ y ∧ y ≠ rotate x ∧ x ≠ rotate y
  symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem triangleDeleted_directions (m : ℕ) : directions (triangleDeleted m) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  exact (hd (rotate d) (rotate (rotate d)) (rotate_difference d)).2.1 rfl

theorem triangleDeleted_complement_degree (m : ℕ) (x : PairSpace m) :
    ((triangleDeleted m)ᶜ).degree x ≤ 2 := by
  have sub : ((triangleDeleted m)ᶜ).neighborFinset x ⊆ {rotate x,rotate (rotate x)} := by
    intro y hy
    obtain ⟨hxy, hn⟩ := (((triangleDeleted m)ᶜ).mem_neighborFinset x y).mp hy
    by_cases h : y = rotate x
    · exact Finset.mem_insert.mpr (Or.inl h)
    · have he : x = rotate y := by
        by_contra hh
        exact hn ⟨hxy,h,hh⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
        rw [he,rotate_thrice])))
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ 2 := (Finset.card_insert_le ..).trans (by simp)

private lemma pair_order (m : ℕ) : Fintype.card (PairSpace m) = 2^(2*m) := by
  simp [PairSpace,Space,Fintype.card_prod,ZMod.card,two_mul,pow_add]

private lemma pair_room (m : ℕ) (hm : 3 ≤ m) : 2*(2*m)*2 < 2^(2*m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show 2*(m+1)=2*m+2 by omega,pow_add]
    omega

/-- For every even dimension at least six the host contains a spanning cube,
although not one nonzero translation is globally available in this labeling. -/
theorem dense_cube_without_directions (m : ℕ) (hm : 3 ≤ m) :
    (∀ x, ((triangleDeleted m)ᶜ).degree x ≤ 2) ∧
    directions (triangleDeleted m) = ∅ ∧ (hypercube (2*m)).IsContained (triangleDeleted m) :=
  ⟨triangleDeleted_complement_degree m,triangleDeleted_directions m,
    cube_of_degree_product (2*m) 2 (triangleDeleted m) (pair_order m)
      (fun x => by simpa only [degree_nat] using triangleDeleted_complement_degree m x) (pair_room m hm)⟩

#print axioms dense_cube_without_directions
end
end CubePacking
