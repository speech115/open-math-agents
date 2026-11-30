import FormalConjectures.Millennium.BSD
import Mathlib

/-! Comparing torsion layers under a pair of additive maps whose composite is scalar. -/
namespace ShaDyadicTransfer

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev layer (A : Type*) [AddCommGroup A] (m : ℕ) :=
  {x : A // m • x = 0}

/-- The odd-to-m factor of the scalar contributes nothing to the kernel on m-torsion. -/
private theorem kernel_killed {m s u : ℕ} (cop : u.Coprime m) (x : A)
    (layer_mem : m • x = 0) (killed : (s*u) • x = 0) : s • x = 0 := by
  have hm := addOrderOf_dvd_of_nsmul_eq_zero layer_mem
  have hd := addOrderOf_dvd_of_nsmul_eq_zero killed
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((cop.symm.coprime_dvd_left hm).dvd_of_dvd_mul_right hd)

/-- Embed the entire m-torsion layer into a product using the image of the
restricted map and its kernel. The source need not be known finite. -/
noncomputable def layerEmbedding (f : A →+ B) (g : B →+ A) {s u m : ℕ}
    (gf : ∀ x, g (f x) = (s*u) • x) (cop : u.Coprime m) :
    layer A m ↪ layer B m × layer A s := by
  let K := (nsmulAddMonoidHom (α := A) m).ker
  let F := f.comp K.subtype
  let im : F.range ↪ layer B m := {
    toFun := fun z => ⟨z.val, by
      obtain ⟨x, hx⟩ := z.property
      change f (x : A) = z.val at hx
      rw [← hx, ← map_nsmul]
      have h : m • (x : A) = 0 := x.property
      rw [h, map_zero]⟩
    inj' := fun _ _ h => Subtype.ext (congrArg (fun z : layer B m => z.val) h) }
  let ker : F.ker ↪ layer A s := {
    toFun := fun x => ⟨x.val.val, by
      apply kernel_killed cop _ x.val.property
      rw [← gf]
      have h : f x.val.val = 0 := x.property
      rw [h, map_zero]⟩
    inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : layer A s => z.val) h)) }
  let split : K ≃ F.range × F.ker :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup.trans
      ((QuotientAddGroup.quotientKerEquivRange F).toEquiv.prodCongr (Equiv.refl _))
  exact split.toEmbedding.trans (im.prodMap ker)

/-- A fixed layer index s controls every comparison with
m coprime to u. The multiplicative constant itself depends on the source group. -/
theorem layer_card_le (f : A →+ B) (g : B →+ A) {s u m : ℕ}
    (gf : ∀ x, g (f x) = (s*u) • x) (cop : u.Coprime m)
    [Finite (layer B m)] [Finite (layer A s)] :
    Nat.card (layer A m) ≤ Nat.card (layer B m) * Nat.card (layer A s) := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (layerEmbedding f g gf cop).injective

theorem dyadic_bound (f : A →+ B) (g : B →+ A) {v u M : ℕ}
    (gf : ∀ x, g (f x) = (2^v*u) • x) (oddPart : u.Coprime 2)
    [Finite (layer A (2^v))] (finiteB : ∀ n : ℕ, Finite (layer B (2^n)))
    (boundB : ∀ n : ℕ, Nat.card (layer B (2^n)) ≤ M) (n : ℕ) :
    Nat.card (layer A (2^n)) ≤ M * Nat.card (layer A (2^v)) := by
  let := finiteB n
  exact (layer_card_le f g gf (oddPart.pow_right n)).trans (Nat.mul_le_mul_right _ (boundB n))

/-- A plateau of kernels propagates at every subsequent step, without any
finiteness hypothesis. -/
theorem propagate_plateau {r : ℕ}
    (plateau : ∀ x : A, (2^(r+1) : ℕ) • x = 0 → (2^r : ℕ) • x = 0)
    (n : ℕ) (x : A) (hx : (2^n : ℕ) • x = 0) : (2^r : ℕ) • x = 0 := by
  induction n generalizing x with
  | zero => simpa using congrArg (fun z : A => (2^r : ℕ) • z) (show x = 0 by simpa using hx)
  | succ n ih =>
    apply plateau
    rw [pow_succ, mul_smul]
    apply ih
    rwa [← mul_smul, ← pow_succ]

/-- Only v extra levels are required on the other side of a scalar composite
of degree 2^v times an odd number. -/
theorem transfer_plateau (f : A →+ B) (g : B →+ A) {v u r : ℕ}
    (gf : ∀ x, g (f x) = (2^v*u) • x) (oddPart : u.Coprime 2)
    (plateau : ∀ y : B, (2^(r+1) : ℕ) • y = 0 → (2^r : ℕ) • y = 0)
    (n : ℕ) (x : A) (hx : (2^n : ℕ) • x = 0) : (2^(r+v) : ℕ) • x = 0 := by
  have h := propagate_plateau plateau n (f x) (by rw [← map_nsmul, hx, map_zero])
  apply kernel_killed (oddPart.pow_right n) x hx
  rw [pow_add, Nat.mul_assoc, mul_smul, ← gf, ← map_nsmul, h, map_zero]

#print axioms layer_card_le
#print axioms dyadic_bound
#print axioms propagate_plateau
#print axioms transfer_plateau

/-- Once a plateau is known on B, a single finite layer on A gives both
finiteness of all dyadic layers and an attained uniform bound on A. -/
theorem bound_of_transferred_plateau (f : A →+ B) (g : B →+ A) {v u r : ℕ}
    (gf : ∀ x, g (f x) = (2^v*u) • x) (oddPart : u.Coprime 2)
    (plateau : ∀ y : B, (2^(r+1) : ℕ) • y = 0 → (2^r : ℕ) • y = 0)
    [Finite (layer A (2^(r+v)))] (n : ℕ) :
    Finite (layer A (2^n)) ∧ Nat.card (layer A (2^n)) ≤ Nat.card (layer A (2^(r+v))) := by
  let inc (x : layer A (2^n)) : layer A (2^(r+v)) :=
    ⟨x.val, transfer_plateau f g gf oddPart plateau n x.val x.property⟩
  have inj : Function.Injective inc := fun _ _ eq =>
    Subtype.ext (congrArg (fun z : layer A (2^(r+v)) => z.val) eq)
  exact ⟨Finite.of_injective inc inj, Nat.card_le_card_of_injective inc inj⟩

#print axioms bound_of_transferred_plateau

open CategoryTheory ContinuousCohomology TopRep

private theorem map_local_zero {K H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ K} (h : X ⟶ Y) (j : H →ₜ* K) (n : ℕ) (x : continuousCohomology n X)
    (hx : (ContinuousCohomology.map j (X := X) (𝟙 (res (j : H →* K) X)) n).hom x = 0) :
    (ContinuousCohomology.map j (X := Y) (𝟙 (res (j : H →* K) Y)) n).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id K) (X := X) h n).hom x) = 0 := by
  let hj := (resFunctor (j : H →* K)).map h
  have comm :
      CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id K) (X := X) h n)
        (ContinuousCohomology.map j (X := Y) (𝟙 (res (j : H →* K) Y)) n) =
      CategoryStruct.comp (ContinuousCohomology.map j (X := X) (𝟙 (res (j : H →* K) X)) n)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H) (X := res (j : H →* K) X) hj n) := by
    have lhs := ContinuousCohomology.map_comp (X := X) (ContinuousMonoidHom.id K) j
      h (𝟙 (res (j : H →* K) Y)) n
    have rhs := ContinuousCohomology.map_comp (X := X) j (ContinuousMonoidHom.id H)
      (𝟙 (res (j : H →* K) X)) hj n
    apply lhs.symm.trans
    apply Eq.trans _ rhs
    rfl
  have eq := ConcreteCategory.congr_hom comm x
  change _ = (ContinuousCohomology.map (ContinuousMonoidHom.id H) (X := res (j : H →* K) X) hj n).hom
    ((ContinuousCohomology.map j (X := X) (𝟙 (res (j : H →* K) X)) n).hom x) at eq
  apply eq.trans
  rw [hx, map_zero]

private theorem map_mem_sha {K : Type} [Field K] {V : Type} (L : V → Type)
    [∀ v, Field (L v)] [∀ v, Algebra K (L v)]
    {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)} (h : X ⟶ Y) (n : ℕ)
    (x : continuousCohomology n X) (hx : x ∈ ContinuousCohomology.tateShafarevich L X n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := X) h n).hom x ∈
      ContinuousCohomology.tateShafarevich L Y n := by
  rw [mem_tateShafarevich] at hx ⊢
  exact fun v => map_local_zero h _ n x (hx v)

/-- The actual registered Sha subgroup, at all finite and infinite places,
is functorial under a morphism of the geometric Galois representations. -/
noncomputable def shaMap {E F : WeierstrassCurve.Affine ℚ}
    (h : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich := by
  let f := (ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (X := E.galoisRepresentation) h 1).hom.toAddMonoidHom
  exact (f.comp E.tateShafarevich.subtype).codRestrict F.tateShafarevich (fun x =>
    ⟨map_mem_sha _ h 1 x.val x.property.1, map_mem_sha _ h 1 x.val x.property.2⟩)

#print axioms shaMap

theorem shaMap_comp_apply {E F T : WeierstrassCurve.Affine ℚ}
    (h : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (k : F.galoisRepresentation ⟶ T.galoisRepresentation) (x : E.tateShafarevich) :
    shaMap k (shaMap h x) = shaMap (CategoryStruct.comp h k) x := by
  have comp := ContinuousCohomology.map_comp (X := E.galoisRepresentation)
    (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _) h k 1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom comp x.val).symm

/-- To transfer a concrete bound, it suffices to compute the composite action
on global H¹. Preservation of all local conditions is already built into shaMap. -/
theorem sha_dyadic_bound {E F : WeierstrassCurve.Affine ℚ}
    (h : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (k : F.galoisRepresentation ⟶ E.galoisRepresentation) {v u M : ℕ}
    (scalar : ∀ x : continuousCohomology 1 E.galoisRepresentation,
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := E.galoisRepresentation)
        (CategoryStruct.comp h k) 1).hom x = (2^v*u) • x)
    (cop : u.Coprime 2) [Finite (layer E.tateShafarevich (2^v))]
    (finiteF : ∀ n : ℕ, Finite (layer F.tateShafarevich (2^n)))
    (boundF : ∀ n : ℕ, Nat.card (layer F.tateShafarevich (2^n)) ≤ M) (n : ℕ) :
    Nat.card (layer E.tateShafarevich (2^n)) ≤ M * Nat.card (layer E.tateShafarevich (2^v)) := by
  apply dyadic_bound (shaMap h) (shaMap k) _ cop finiteF boundF n
  intro x
  rw [shaMap_comp_apply]
  exact Subtype.ext (scalar x.val)

#print axioms shaMap_comp_apply
#print axioms sha_dyadic_bound

section Coefficients
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (j : H →ₜ* G) {X : TopRep ℤ G} {Y : TopRep ℤ H}

private theorem resolution_add (h k : res (j : H →* G) X ⟶ Y) (i : ℕ) :
    resolutionMap j (X := X) (h+k) i = resolutionMap j (X := X) h i +
      resolutionMap j (X := X) k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
    rfl

private theorem cochains_add (h k : res (j : H →* G) X ⟶ Y) :
    cochainsMap j (X := X) (h+k) = cochainsMap j (X := X) h + cochainsMap j (X := X) k := by
  ext i : 1
  rw [HomologicalComplex.add_f_apply, cochainsMap_f, resolution_add]
  rfl

/-- Continuous cohomology is additive in the coefficient morphism, including
when the group is changed by restriction along j. -/
theorem map_add_coeff (h k : res (j : H →* G) X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map j (X := X) (h+k) n =
    ContinuousCohomology.map j (X := X) h n + ContinuousCohomology.map j (X := X) k n := by
  unfold ContinuousCohomology.map
  rw [cochains_add, HomologicalComplex.homologyMap_add]

theorem map_nsmul_coeff (h : res (j : H →* G) X ⟶ Y) (d n : ℕ) :
    ContinuousCohomology.map j (X := X) (d • h) n =
    d • ContinuousCohomology.map j (X := X) h n := by
  let f : (res (j : H →* G) X ⟶ Y) →+ (continuousCohomology n X ⟶ continuousCohomology n Y) :=
    AddMonoidHom.mk' (fun h => ContinuousCohomology.map j (X := X) h n)
      (fun h k => map_add_coeff j h k n)
  exact f.map_nsmul d h

end Coefficients

theorem shaMap_scalar {E : WeierstrassCurve.Affine ℚ} (d : ℕ) (x : E.tateShafarevich) :
    shaMap (d • 𝟙 E.galoisRepresentation) x = d • x := by
  apply Subtype.ext
  change (ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := E.galoisRepresentation)
    (d • 𝟙 E.galoisRepresentation) 1).hom x.val = d • x.val
  have eq := map_nsmul_coeff (X := E.galoisRepresentation) (ContinuousMonoidHom.id _)
    (𝟙 E.galoisRepresentation) d 1
  apply (congrArg (fun a : continuousCohomology 1 E.galoisRepresentation ⟶
      continuousCohomology 1 E.galoisRepresentation => a.hom x.val) eq).trans
  rw [ContinuousCohomology.map_id, TopModuleCat.hom_nsmul]
  rfl

theorem sha_bound_of_rep_composite {E F : WeierstrassCurve.Affine ℚ}
    (h : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (k : F.galoisRepresentation ⟶ E.galoisRepresentation) {v u M : ℕ}
    (scalar : CategoryStruct.comp h k = (2^v*u) • 𝟙 E.galoisRepresentation)
    (cop : u.Coprime 2) [Finite (layer E.tateShafarevich (2^v))]
    (finiteF : ∀ n : ℕ, Finite (layer F.tateShafarevich (2^n)))
    (boundF : ∀ n : ℕ, Nat.card (layer F.tateShafarevich (2^n)) ≤ M) (n : ℕ) :
    Nat.card (layer E.tateShafarevich (2^n)) ≤ M * Nat.card (layer E.tateShafarevich (2^v)) :=
  dyadic_bound (shaMap h) (shaMap k)
    (fun x => (shaMap_comp_apply h k x).trans (scalar ▸ shaMap_scalar _ x)) cop finiteF boundF n

#print axioms map_add_coeff
#print axioms map_nsmul_coeff
#print axioms shaMap_scalar
#print axioms sha_bound_of_rep_composite

/-- Package a Galois-equivariant additive map of geometric points, with the
discrete topology used in the catalogue, as a coefficient morphism. -/
noncomputable def representationHom {E F : WeierstrassCurve.Affine ℚ}
    (f : E.galoisRepresentation →+ F.galoisRepresentation)
    (equivariant : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.galoisRepresentation),
      f (E.galoisRepresentation.ρ σ P) = F.galoisRepresentation.ρ σ (f P)) :
    E.galoisRepresentation ⟶ F.galoisRepresentation := by
  classical
  letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  exact TopRep.ofHom (ρ := E.galoisRepresentation.ρ) (σ := F.galoisRepresentation.ρ) {
    toContinuousLinearMap := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (fun P => equivariant σ P) }

private theorem representationHom_comp_scalar {E F : WeierstrassCurve.Affine ℚ}
    (f : E.galoisRepresentation →+ F.galoisRepresentation)
    (g : F.galoisRepresentation →+ E.galoisRepresentation)
    (ef : ∀ σ P, f (E.galoisRepresentation.ρ σ P) = F.galoisRepresentation.ρ σ (f P))
    (eg : ∀ σ P, g (F.galoisRepresentation.ρ σ P) = E.galoisRepresentation.ρ σ (g P))
    (d : ℕ) (gf : ∀ P, g (f P) = d • P) :
    CategoryStruct.comp (representationHom f ef) (representationHom g eg) =
      d • 𝟙 E.galoisRepresentation := by
  apply TopRep.hom_ext
  ext P
  change g (f P) = _
  apply (gf P).trans
  clear gf
  induction d with
  | zero => simp only [zero_smul, hom_zero]; rfl
  | succ d ih =>
    rw [succ_nsmul, succ_nsmul, hom_add]
    change d • P + P = ((d • 𝟙 E.galoisRepresentation).hom P) + P
    exact congrArg (fun z => z + P) ih

/-- A pointwise scalar identity on geometric points suffices even when the
scalar degree is even. No cohomology identity is taken as input. -/
theorem sha_bound_of_point_maps {E F : WeierstrassCurve.Affine ℚ}
    (f : E.galoisRepresentation →+ F.galoisRepresentation)
    (g : F.galoisRepresentation →+ E.galoisRepresentation)
    (ef : ∀ σ P, f (E.galoisRepresentation.ρ σ P) = F.galoisRepresentation.ρ σ (f P))
    (eg : ∀ σ P, g (F.galoisRepresentation.ρ σ P) = E.galoisRepresentation.ρ σ (g P))
    {v u M : ℕ} (gf : ∀ P, g (f P) = (2^v*u) • P) (cop : u.Coprime 2)
    [Finite (layer E.tateShafarevich (2^v))]
    (finiteF : ∀ n : ℕ, Finite (layer F.tateShafarevich (2^n)))
    (boundF : ∀ n : ℕ, Nat.card (layer F.tateShafarevich (2^n)) ≤ M) (n : ℕ) :
    Nat.card (layer E.tateShafarevich (2^n)) ≤ M * Nat.card (layer E.tateShafarevich (2^v)) :=
  sha_bound_of_rep_composite (representationHom f ef) (representationHom g eg)
    (representationHom_comp_scalar f g ef eg _ gf) cop finiteF boundF n

#print axioms sha_bound_of_point_maps

/-- Fibres of doubling on the next layer inject into the first layer after
choosing one preimage in each nonempty fibre. -/
private noncomputable def doubleEmbedding (A : Type*) [AddCommGroup A] (n : ℕ) :
    layer A (2^(n+1)) ↪ layer A (2^n) × layer A 2 := by
  classical
  let sectionPoint (y : A) : A := if h : ∃ z : A, 2 • z = y then h.choose else 0
  have section_eq (x : A) : 2 • sectionPoint (2 • x) = 2 • x := by
    have ex : ∃ z : A, 2 • z = 2 • x := ⟨x,rfl⟩
    simpa only [sectionPoint, dif_pos ex] using ex.choose_spec
  refine ⟨fun x => (⟨2 • x.val, ?_⟩, ⟨x.val - sectionPoint (2 • x.val), ?_⟩), ?_⟩
  · rw [← mul_nsmul, ← pow_succ']
    exact x.property
  · rw [nsmul_sub, section_eq, sub_self]
  · intro x y eq
    have hx := congrArg (fun z : layer A (2^n) × layer A 2 => z.1.val) eq
    have hy := congrArg (fun z : layer A (2^n) × layer A 2 => z.2.val) eq
    change 2 • x.val = 2 • y.val at hx
    change x.val - sectionPoint (2 • x.val) = y.val - sectionPoint (2 • y.val) at hy
    rw [hx] at hy
    exact Subtype.ext (sub_left_inj.mp hy)

theorem dyadic_card_from_two (A : Type*) [AddCommGroup A] [Finite (layer A 2)] (n : ℕ) :
    Finite (layer A (2^n)) ∧ Nat.card (layer A (2^n)) ≤ Nat.card (layer A 2)^n := by
  induction n with
  | zero =>
    have : Subsingleton (layer A (2^0)) := ⟨fun x y => Subtype.ext (by
      have hx : x.val = 0 := by simpa using x.property
      have hy : y.val = 0 := by simpa using y.property
      exact hx.trans hy.symm)⟩
    exact ⟨inferInstance, by rw [Nat.card_of_subsingleton (⟨0, nsmul_zero _⟩ : layer A (2^0)), pow_zero]⟩
  | succ n ih =>
    let := ih.1
    let emb := doubleEmbedding A n
    refine ⟨Finite.of_injective emb emb.injective, ?_⟩
    have le := Nat.card_le_card_of_injective emb emb.injective
    rw [Nat.card_prod] at le
    rw [pow_succ]
    exact le.trans (Nat.mul_le_mul_right _ ih.2)

/-- The arithmetic finiteness inputs reduce to the two first layers. -/
theorem sha_bound_from_two {E F : WeierstrassCurve.Affine ℚ}
    (f : E.galoisRepresentation →+ F.galoisRepresentation)
    (g : F.galoisRepresentation →+ E.galoisRepresentation)
    (ef : ∀ σ P, f (E.galoisRepresentation.ρ σ P) = F.galoisRepresentation.ρ σ (f P))
    (eg : ∀ σ P, g (F.galoisRepresentation.ρ σ P) = E.galoisRepresentation.ρ σ (g P))
    {v u M : ℕ} (gf : ∀ P, g (f P) = (2^v*u) • P) (cop : u.Coprime 2)
    [Finite (layer E.tateShafarevich 2)] [Finite (layer F.tateShafarevich 2)]
    (boundF : ∀ n : ℕ, Nat.card (layer F.tateShafarevich (2^n)) ≤ M) (n : ℕ) :
    Nat.card (layer E.tateShafarevich (2^n)) ≤ M * Nat.card (layer E.tateShafarevich 2)^v := by
  obtain ⟨fin,card⟩ := dyadic_card_from_two E.tateShafarevich v
  exact (sha_bound_of_point_maps f g ef eg gf cop
    (fun j => (dyadic_card_from_two F.tateShafarevich j).1) boundF n).trans
    (Nat.mul_le_mul_left _ card)

#print axioms dyadic_card_from_two
#print axioms sha_bound_from_two
end ShaDyadicTransfer
