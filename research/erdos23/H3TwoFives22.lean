import TwoFivesFrontier22

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
open private neighbor_independent from AdjacentNine
variable {V : Type} [Fintype V]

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
  let d := fun x => (NB x).card
  (¬∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34) →
  m=21 ∨ (m=22 ∧ (∀ x∈B,2≤d x ∧ d x≤5) ∧
    ((B.filter fun x => d x=3).card+2*(B.filter fun x => d x=2).card=2) ∧
    ∃ p∈B,∃ q∈B,p≠q ∧ ¬G.Adj p q ∧ (B.filter fun x => d x=5)={p,q} ∧
      G.degree p=8 ∧ G.degree q=8 ∧ 3≤(NB p∩NB q).card)

private theorem close (G : SimpleGraph V) (order : Fintype.card V=22) : residual G := by
  intro a sat mass cap many deg A T three B m NB d bad
  have cases := FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad
  change m=21 ∨ m=22 at cases
  rcases cases with done|m22
  · exact Or.inl done
  exact Or.inr ⟨m22,TwoFivesFrontier22.remaining G sat order mass cap many a deg three m22 bad⟩

/-- Possible exterior degrees and common neighbours in the full-triple subcase of H3. -/
theorem check_full_triple_two_fives (G : SimpleGraph (Fin 22)) : residual G := close G (Fintype.card_fin 22)
#print axioms check_full_triple_two_fives

private noncomputable def sixNeighbours (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G → G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  let d := fun x => (G.neighborFinset x∩B).card
  (G.induce (B : Set V)).edgeFinset.card=22 → (∑ x∈B,(4-d x))≤2 →
  (∃ v∈B,d v=6) → ∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤32

private theorem close_six (G : SimpleGraph V) (order : Fintype.card V=22) : sixNeighbours G := by
  intro a sat mass cap deg A T three B d m small h
  obtain ⟨v,vb,six⟩ := h
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  apply SixNeighbours22.cut G sat.prop F cap _ _ m small vb six
  · intro i hi j hj
    exact neighbor_independent G sat.prop a i j hi hj
  · exact fun _ h _ k o => ExteriorTypes85.dominates G sat h k o

/-- With six exterior neighbours and shortfall at most two, at most sixteen edges suffice. -/
theorem check_full_triple_six_neighbours (G : SimpleGraph (Fin 22)) : sixNeighbours G := close_six G (Fintype.card_fin 22)
#print axioms check_full_triple_six_neighbours
