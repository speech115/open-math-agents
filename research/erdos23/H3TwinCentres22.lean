import FourOverlapCut22

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
variable {V : Type} [Fintype V]

private noncomputable def positive (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
  G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  let NB := fun x => G.neighborFinset x∩B
  (G.induce (B : Set V)).edgeFinset.card=22 →
  ∀ p∈B,∀ q∈B,p≠q → (NB p).card=5 → (NB q).card=5 → NB p≠NB q →
  ∃ f : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)≤34

private theorem close (G : SimpleGraph V) (order : Fintype.card V=22) : positive G := by
  intro a sat mass cap many deg A T three B NB m p pb q qb ne dp dq different
  exact FourOverlapCut22.cut G sat order mass cap many a deg three m pb qb ne dp dq different

/-- Seventeen monochromatic edges suffice when the exterior neighbourhoods
of the two degree-five centres differ. -/
theorem check_distinct_exterior_centres_cut (G : SimpleGraph (Fin 22)) : positive G := close G (Fintype.card_fin 22)
#print axioms check_distinct_exterior_centres_cut

private noncomputable def residual (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
  G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  let m := (G.induce (B : Set V)).edgeFinset.card
  let NB := fun x => G.neighborFinset x∩B
  (¬∃ f : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)≤34) →
  m=21 ∨ (m=22 ∧ ∃ p∈B,∃ q∈B,p≠q ∧ ¬G.Adj p q ∧ (B.filter fun x => (NB x).card=5)={p,q} ∧
    G.degree p=8 ∧ G.degree q=8 ∧ (NB p=NB q ∧ G.neighborFinset p=G.neighborFinset q))

private theorem reduce (G : SimpleGraph V) (order : Fintype.card V=22) : residual G := by
  intro a sat mass cap many deg A T three B m NB bad
  have cases := FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad
  change m=21 ∨ m=22 at cases
  rcases cases with done|m22
  · exact Or.inl done
  obtain ⟨p,pb,q,qb,ne,off,only,dp,dq,same⟩ := FourOverlapCut22.remaining G sat order mass cap many a deg three m22 bad
  exact Or.inr ⟨m22,p,pb,q,qb,ne,off,only,dp,dq,same,ExteriorTypes85.lift_twins G sat pb qb same⟩

theorem check_full_triple_twin_centres (G : SimpleGraph (Fin 22)) : residual G := reduce G (Fintype.card_fin 22)
#print axioms check_full_triple_twin_centres
