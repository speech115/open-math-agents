import ExteriorSpectrum22

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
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
  let d := fun x => (G.neighborFinset x∩B).card
  let n := fun j => (B.filter fun x => d x=j).card
  (¬∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34) →
  m=21 ∨ (m=22 ∧
    (∀ x∈B,5≤d x → ∀ y∈B,5≤d y → ¬G.Adj x y) ∧
    (∀ x∈B,2≤d x ∧ d x≤6) ∧
    n 3+2*n 2=n 5+2*n 6 ∧ (n 5+2*n 6=1 ∨ n 5+2*n 6=2))

private theorem close (G : SimpleGraph V) (order : Fintype.card V=22) : residual G := by
  intro a sat mass cap many deg A T three B m d n bad
  have cases := FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad
  change m=21 ∨ m=22 at cases
  rcases cases with done|m22
  · exact Or.inl done
  obtain ⟨ind,lo,hi⟩ := AdjacentHighCut22.remaining G sat order mass cap many a deg three m22 bad
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ⟨bounds,l,h⟩ := ExteriorSpectrum22.counts G B F.sizeB m22 hi
  change n 3+2*n 2=ExteriorBalance22.shortfall G B at l
  change n 5+2*n 6=ExteriorBalance22.shortfall G B at h
  change 1≤ExteriorBalance22.shortfall G B at lo
  change ExteriorBalance22.shortfall G B≤2 at hi
  exact Or.inr ⟨m22,fun x xb hx y yb hy => ind x (mem_filter.mpr ⟨xb,hx⟩) y (mem_filter.mpr ⟨yb,hy⟩),
    bounds,l.trans h.symm,by omega⟩

theorem check_full_triple_exterior_spectrum (G : SimpleGraph (Fin 22)) : residual G := close G (Fintype.card_fin 22)
#print axioms check_full_triple_exterior_spectrum

private noncomputable def adjacent (G : SimpleGraph V) : Prop := ∀ a : V,
  Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G → G.edgeFinset.card=85 → (∀ x,G.degree x≤8) →
  14≤(univ.image (fun x => G.neighborFinset x)).card → G.degree a=8 →
  (univ.filter fun x => G.neighborFinset x=G.neighborFinset a).card=3 →
  let B := (G.neighborFinset a∪(univ.filter fun x => G.neighborFinset x=G.neighborFinset a))ᶜ
  (G.induce (B : Set V)).edgeFinset.card=22 →
  (∃ s∈B,∃ t∈B,G.Adj s t ∧ 5≤(G.neighborFinset s∩B).card ∧ 5≤(G.neighborFinset t∩B).card) →
  ∃ c : V → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)≤34

private theorem close_adjacent (G : SimpleGraph V) (order : Fintype.card V=22) : adjacent G := by
  intro a sat mass cap many deg three B m h
  obtain ⟨s,sb,t,tb,st,hs,ht⟩ := h
  by_contra bad
  have r := AdjacentHighCut22.remaining G sat order mass cap many a deg three m bad
  exact r.1 s (mem_filter.mpr ⟨sb,hs⟩) t (mem_filter.mpr ⟨tb,ht⟩) st

/-- The positive cut statement with the exact ordered loss from H3. -/
theorem check_adjacent_high_exterior_cut (G : SimpleGraph (Fin 22)) : adjacent G := close_adjacent G (Fintype.card_fin 22)
#print axioms check_adjacent_high_exterior_cut
