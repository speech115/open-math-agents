import SevenOrbit15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenClassify15
open SixTraceLabels15 (Label)
open SevenOrbit15 (width word entry perm)
open SixOrbitCheck16 (adjacent grow)
open FiveTotals16 (edgesOn)
open private Fits extend right_volume from SixCoreOrbit16
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private theorem step (D : Finset V) (seven : edgesOn G D=7) (tri : G.CliqueFree 3)
    (n : Label) (k : Fin (width n)) (f : Label ↪ V) (cover : univ.map f=D)
    (fits : Fits G f n (adjacent (word n k))) :
    ∃ (h : Label ↪ V) (l : Fin (width (n.val+1))),univ.map h=D ∧ Fits G h (n.val+1) (adjacent (word (n.val+1) l)) := by
  classical
  obtain ⟨r,h⟩ := extend G f n _ fits
  have cert := SevenOrbit15.checked n k r
  unfold SevenOrbit15.check at cert
  cases eq : entry n k r with
  | count =>
    rw [eq] at cert
    obtain ⟨nn,wrong⟩ := of_decide_eq_true cert
    have full : Fits G f 6 (grow n (word n k) r) := by simpa only [nn] using h
    have val := right_volume G D f cover _ full
    exact False.elim (wrong (by omega))
  | tri a b c =>
    rw [eq] at cert
    simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨⟨ai,bi,ci⟩,ab⟩,bc⟩,ca⟩ := cert
    exact False.elim (neighbor_independent G tri (f a) (f b) (f c)
      ((G.mem_neighborFinset _ _).mpr ((h a b ai bi).mpr ab))
      ((G.mem_neighborFinset _ _).mpr ((h c a ci ai).mpr ca).symm) ((h b c bi ci).mpr bc))
  | good l p =>
    rw [eq] at cert
    obtain ⟨index,front,rel⟩ := of_decide_eq_true cert
    let e := perm n p
    let g := e.toEmbedding.trans f
    have same : univ.map g=D := by
      rw [←cover]; ext v
      simp only [mem_map,mem_univ,true_and]
      exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => ⟨e.symm i,by simpa [g] using hi⟩⟩
    refine ⟨g,⟨l,index⟩,same,?_⟩
    intro i j hi hj
    exact (h (e i) (e j) (front i hi) (front j hj)).trans ((rel i j hi hj) ▸ Iff.rfl)

/-- Classify a triangle-free graph on six representatives with exactly seven edges. -/
theorem classify (D : Finset V) (dc : D.card=6) (seven : edgesOn G D=7) (tri : G.CliqueFree 3) :
    ∃ (k : Fin 4) (f : Label ↪ V),univ.map f=D ∧ ∀ i j,G.Adj (f i) (f j) ↔ SevenEdgeProfiles15.edge k i j=true := by
  classical
  have walk (n : Nat) (hn : n≤6) : ∃ (f : Label ↪ V) (k : Fin (width n)),
      univ.map f=D ∧ Fits G f n (adjacent (word n k)) := by
    induction n with
    | zero =>
      let e := D.equivFinOfCardEq dc
      let f : Label ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
      refine ⟨f,⟨0,by decide⟩,?_,?_⟩
      · ext v
        exact ⟨fun vm => by obtain ⟨i,_,rfl⟩ := mem_map.mp vm; exact (e.symm i).property,
          fun vm => mem_map.mpr ⟨e ⟨v,vm⟩,mem_univ _,by simp [f]⟩⟩
      · intro _ _ hi _; omega
    | succ n ih =>
      obtain ⟨f,k,cover,h⟩ := ih (by omega)
      exact step G D seven tri ⟨n,by omega⟩ k f cover h
  obtain ⟨f,k,cover,h⟩ := walk 6 (by decide)
  let l : Fin 4 := ⟨k.val,k.isLt⟩
  refine ⟨l,f,cover,?_⟩
  intro i j
  have q := h i j i.isLt j.isLt
  rw [SevenOrbit15.final_words l i j] at q
  exact q

#print axioms classify
end Erdos23AdjacentNine.SevenClassify15
