import SixIndependentBudget15

/-! Transfer the finite six-vertex bound to an induced graph, retaining
all edge counts in the final extension. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SixRowBound15
open SixCoreShapes16 (Label)
open SixOrbitCheck16 (width word entry adjacent grow volume)
open SixOrbitData16 (rename)
open FiveTotals16 (edgesOn)
open private Fits extend right_volume from SixCoreOrbit16
open private mask neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem step (D : Finset V) (tri : G.CliqueFree 3)
    (n : Label) (small : n.val<5) (k : Fin (width n)) (f : Label ↪ V) (cover : univ.map f=D)
    (fits : Fits G f n (adjacent (word n k))) :
    ∃ (h : Label ↪ V) (l : Fin (width (n.val+1))),univ.map h=D ∧ Fits G h (n.val+1) (adjacent (word (n.val+1) l)) := by
  classical
  obtain ⟨r,h⟩ := extend G f n _ fits
  have cert := SixOrbitCheck16.checked n k r
  unfold SixOrbitCheck16.check at cert
  cases eq : entry n k r with
  | count =>
    rw [eq] at cert
    obtain ⟨nn,wrong⟩ := of_decide_eq_true cert
    exact False.elim (by omega)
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
    let e := rename p
    let g := e.toEmbedding.trans f
    have same : univ.map g=D := by
      rw [←cover]; ext v
      simp only [mem_map,mem_univ,true_and]
      exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => ⟨e.symm i,by simpa [g] using hi⟩⟩
    refine ⟨g,⟨l,index⟩,same,?_⟩
    intro i j hi hj
    exact (h (e i) (e j) (front i hi) (front j hj)).trans ((rel i j hi hj) ▸ Iff.rfl)

private theorem matrix (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∃ (f : Label ↪ V) (k : Fin 14) (r : Fin 32),univ.map f=D ∧ Fits G f 6 (grow 5 (word 5 k) r) := by
  classical
  have walk (n : Nat) (hn : n≤5) : ∃ (f : Label ↪ V) (k : Fin (width n)),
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
      exact step G D tri ⟨n,by omega⟩ (show n<5 by omega) k f cover h
  obtain ⟨f,k,cover,h⟩ := walk 5 (by decide)
  obtain ⟨r,last⟩ := extend G f 5 _ h
  exact ⟨f,k,r,cover,last⟩

/-- Five distinct maximal independent subsets of size at most three
leave a budget of twenty for their total size plus the edges on D. -/
theorem five_row_bound (tri : G.CliqueFree 3) (D X : Finset V) (dc : D.card=6) (xc : X.card=5)
    (small : ∀ x∈X,(mask G D x).card≤3)
    (maximal : ∀ x∈X,∀ y∈D\(mask G D x),∃ z∈mask G D x,G.Adj y z)
    (inj : Set.InjOn (mask G D) X) :
    edgesOn G D + (∑ x∈X,(mask G D x).card)≤20 := by
  classical
  obtain ⟨f,k,r,cover,fits⟩ := matrix G D dc tri
  let b := grow 5 (word 5 k) r
  have rel (i j : Label) : G.Adj (f i) (f j) ↔ b i j=true := fits i j i.isLt j.isLt
  have inD (i : Label) : f i∈D := cover ▸ mem_map_of_mem _ (mem_univ _)
  let row := fun x => univ.filter fun j => G.Adj x (f j)
  have actual (x) : (row x).map f=mask G D x := by
    ext v; constructor
    · intro h
      obtain ⟨i,im,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,inD i⟩
    · intro h
      obtain ⟨xv,vd⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩
  have eqsize (x) : (row x).card=(mask G D x).card := (card_map ..).symm.trans (congrArg card (actual x))
  have rr : Set.InjOn row X := fun x xm y ym e => inj xm ym ((actual x).symm.trans ((congrArg (Finset.map f) e).trans (actual y)))
  have valid : X.image row⊆SixIndependentBudget15.rows b := by
    intro s sm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    refine mem_filter.mpr ⟨mem_univ _,(eqsize x).le.trans (small x xm),?_,?_⟩
    · intro i im j jm
      exact Bool.eq_false_iff.mpr fun ij => neighbor_independent G tri x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((rel i j).mpr ij)
    · intro i off
      have outside : f i∉mask G D x := by
        intro hit
        have m : f i∈(row x).map f := (actual x).symm ▸ hit
        obtain ⟨j,jm,e⟩ := mem_map.mp m
        exact off (f.injective e ▸ jm)
      obtain ⟨v,vm,iv⟩ := maximal x xm (f i) (mem_sdiff.mpr ⟨inD i,outside⟩)
      obtain ⟨j,jm,rfl⟩ := mem_map.mp ((actual x).symm ▸ vm)
      exact ⟨j,jm,(rel i j).mp iv⟩
  have tf (i j h) (ij : b i j=true) (jh : b j h=true) : b i h=false :=
    Bool.eq_false_iff.mpr fun ih => neighbor_independent G tri (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((rel i j).mpr ij).symm)
      ((G.mem_neighborFinset _ _).mpr ((rel j h).mpr jh)) ((rel i h).mpr ih)
  have ht := SixIndependentBudget15.budget k r _ ((card_image_of_injOn rr).trans xc) valid tf
  change volume b+2*(∑ s∈X.image row,s.card)≤40 at ht
  rw [right_volume G D f cover b fits,sum_image rr,sum_congr rfl (fun x _ => eqsize x)] at ht
  omega

#print axioms five_row_bound
end Erdos23AdjacentNine.SixRowBound15
