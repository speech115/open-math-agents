import TwoFivesModel22

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
variable {V : Type} [Fintype V]

private noncomputable def reduction (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
  G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  (G.induce (B : Set V)).edgeFinset.card=22 →
  (¬∃ f : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)≤34) →
  ∃ c : ℕ,∃ e : Fin 22 ≃ V,TwoFivesModel22.Model G e c

private theorem close (G : SimpleGraph V) (order : Fintype.card V=22) : reduction G := by
  intro a sat mass cap many deg A T three B m bad
  exact TwoFivesModel22.complete G sat order mass cap many a deg three m bad

/-- Every counterexample in the full-triple, 22-exterior-edge stratum can be reconstructed
from a labelled exterior on eleven vertices and eight maximal independent rows. -/
theorem check_full_triple_two_fives_model (G : SimpleGraph (Fin 22)) : reduction G :=
  close G (Fintype.card_fin 22)

#print axioms check_full_triple_two_fives_model
