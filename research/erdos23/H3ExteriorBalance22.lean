import ShoreFrontier22

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
variable {V : Type} [Fintype V]

private noncomputable def claim (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
  G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  let m := (G.induce (B : Set V)).edgeFinset.card
  (¬∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34) →
  m=21 ∨ (m=22 ∧ (
    ((∀ x∈B,5≤(G.neighborFinset x∩B).card → ∀ y∈B,5≤(G.neighborFinset y∩B).card → ¬G.Adj x y) ∧
      (∑ x∈B,(4-(G.neighborFinset x∩B).card))∈Finset.Icc 1 2) ∨
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ ∃ z,
      let X := G.neighborFinset s∩B
      let Y := G.neighborFinset t∩B
      let u := (G.neighborFinset z∩X).card
      let v := (G.neighborFinset z∩Y).card
      X.card=5 ∧ Y.card=5 ∧ Disjoint X Y ∧ z∉X∪Y ∧ (X∪Y)∪{z}=B ∧
      ((u=1 ∧ v=2) ∨ (u=2 ∧ v=3 ∧ G.degree z=6))))

private theorem close (G : SimpleGraph V) (order : Fintype.card V=22) : claim G := by
  intro a sat mass cap many deg A T three B m bad
  have h := FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad
  change m=21 ∨ m=22 at h
  rcases h with done|e
  · exact Or.inl done
  refine Or.inr ⟨e,?_⟩
  rcases ShoreFrontier22.remaining G sat order mass cap many a deg three e bad with ⟨ind,l,h⟩|⟨s,sb,t,tb,st,z,L,k⟩
  · exact Or.inl ⟨fun x xb hx y yb hy => ind x (mem_filter.mpr ⟨xb,hx⟩) y (mem_filter.mpr ⟨yb,hy⟩),mem_Icc.mpr ⟨l,h⟩⟩
  · exact Or.inr ⟨s,sb,t,tb,st,z,L.xs,L.ys,L.sep,L.out,L.cover,k⟩

theorem check_full_triple_frontier (G : SimpleGraph (Fin 22)) : claim G := close G (Fintype.card_fin 22)
#print axioms check_full_triple_frontier

private noncomputable def shortfallCut (G : SimpleGraph V) : Prop := ∀ a : V,
  G.CliqueFree 3 → G.edgeFinset.card=85 → (∀ x,G.degree x≤8) → G.degree a=8 →
  let A := G.neighborFinset a
  let T := univ.filter fun x => G.neighborFinset x=A
  T.card=3 →
  let B := (A∪T)ᶜ
  (G.induce (B : Set V)).edgeFinset.card=22 →
  (∀ x∈B,5≤(G.neighborFinset x∩B).card → ∀ y∈B,5≤(G.neighborFinset y∩B).card → ¬G.Adj x y) →
  3≤∑ x∈B,(4-(G.neighborFinset x∩B).card) →
  ∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤32

private theorem independent (G : SimpleGraph V) (order : Fintype.card V=22) : shortfallCut G := by
  intro a tri mass cap deg A T three B m ind deficit
  have F := TripleExteriorFrame85.frame G tri order mass a deg three
  have ⟨c,h⟩ := ExteriorBalance22.independent_high G F cap m (fun x hx y hy =>
    ind x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  change 3≤ExteriorBalance22.shortfall G (TripleExteriorFrame85.exterior G a) at deficit
  exact ⟨c,show lossOn G univ c≤32 by omega⟩

theorem check_independent_shortfall (G : SimpleGraph (Fin 22)) : shortfallCut G := independent G (Fintype.card_fin 22)
#print axioms check_independent_shortfall
