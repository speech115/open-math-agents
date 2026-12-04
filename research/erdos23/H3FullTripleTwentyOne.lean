import FullCentreTwentyOne85

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical

variable {V : Type} [Fintype V]

private noncomputable def positive (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G → G.edgeFinset.card=85 →
  (∀ x,G.degree x≤8) → 14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
    let A := G.neighborFinset a
    let T := univ.filter fun x => G.neighborFinset x=A
    T.card=3 →
    let B := (A∪T)ᶜ
    (G.induce (B : Set V)).edgeFinset.card=22 →
    ∃ f : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)≤34

private theorem positiveProof (G : SimpleGraph V) (order : Fintype.card V=22) : positive G := by
  intro a sat mass cap many deg A T three B m
  exact TwinCentresCut22.cut G sat order mass cap many a deg three m

/-- The entire 22-edge exterior case of the 85-edge full-triple stratum. -/
theorem check_full_triple_22_cut (G : SimpleGraph (Fin 22)) : positive G := positiveProof G (Fintype.card_fin 22)

private noncomputable def residual (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G → G.edgeFinset.card=85 →
  (∀ x,G.degree x≤8) → 14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
    let A := G.neighborFinset a
    let T := univ.filter fun x => G.neighborFinset x=A
    T.card=3 →
    let B := (A∪T)ᶜ
    let NB := fun x => G.neighborFinset x∩B
    let high := B.filter fun x => (NB x).card=5
    let edges := fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card
    (¬∃ f : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ f i=f j then (1:ℕ) else 0)≤34) →
    edges B=21 ∧ (∀ u∈A,G.degree u=8 ∧ (NB u).card=5) ∧ 4≤(A.image NB).card ∧
      (∀ x∈B,(NB x).card≤5) ∧ high.card≤2 ∧ (∀ x∈high,∀ y∈high,x≠y → G.Adj x y) ∧
      ∀ p∈high,G.degree p=8 → edges (B\NB p)≤1 ∧
        ((∀ x∈NB p,(NB x).card≠5) → edges (B\NB p)=1 ∧ ∀ x∈NB p,(NB x).card=4)

private theorem residualProof (G : SimpleGraph V) (order : Fintype.card V=22) : residual G := by
  intro a sat mass cap many deg A T three B NB high edges bad
  obtain ⟨rows,diverse,capB,two,clique⟩ := FullTripleTwentyOne85.profile G sat order mass cap many a deg three bad
  refine ⟨FullTripleTwentyOne85.remaining G sat order mass cap many a deg three bad,rows,diverse,capB,two,clique,?_⟩
  intro p hp gp
  obtain ⟨pb,dp⟩ := mem_filter.mp hp
  exact FullCentreTwentyOne85.one_edge G sat order mass cap many a deg three bad pb gp dp

/-- A counterexample with a full triple has exactly 21 exterior edges.
The eight full rows and the exterior degree-five vertices satisfy the bounds
below. For any degree-five centre of global degree eight, its six exterior
non-neighbours (including itself) span at most one edge. -/
theorem check_full_triple_21_profile (G : SimpleGraph (Fin 22)) : residual G := residualProof G (Fintype.card_fin 22)

#print axioms check_full_triple_22_cut
#print axioms check_full_triple_21_profile
