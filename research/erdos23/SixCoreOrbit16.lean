import SixOrbitCheck16

/-! Relabel an actual six-vertex induced graph by inserting one vertex
at a time and applying the certified permutations. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCoreOrbit16
open SixCoreShapes16 (Label neighbours)
open SixOrbitCheck16 (Matrix width word entry adjacent grow volume)
open SixOrbitData16 (rename)
open FiveTotals16 (edgesOn)
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def Fits (f : Label ↪ V) (n : Nat) (b : Matrix) : Prop :=
  ∀ i j : Label,i.val<n → j.val<n → (G.Adj (f i) (f j) ↔ b i j=true)

omit [Fintype V] in
private theorem extend (f : Label ↪ V) (n : Label) (w : Nat) (fits : Fits G f n (adjacent w)) :
    ∃ r : Fin (2^n.val),Fits G f (n.val+1) (grow n w r) := by
  classical
  let bit := fun i : Fin n.val => decide (G.Adj (f n) (f ⟨i.val,by omega⟩))
  let bits := List.ofFn bit
  let b := BitVec.ofBoolListLE bits
  let r : Fin (2^n.val) := ⟨b.toNat,BitVec.toNat_lt_twoPow_of_le (by simp [bits])⟩
  have look (i : Label) (hi : i.val<n.val) : r.val.testBit i.val=decide (G.Adj (f n) (f i)) := by
    change b.getLsbD i.val=_
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [bits,bit,hi]
  refine ⟨r,?_⟩
  intro i j hi hj
  by_cases eq : i=j
  · subst j; simp [grow]
  by_cases ie : i=n
  · subst i; have h : j.val<n.val := by have ne : j.val≠n.val := fun e => eq (Fin.ext e.symm); omega
    simp only [grow,eq,↓reduceIte,look j h,decide_eq_true_eq]
  by_cases je : j=n
  · subst j; have h : i.val<n.val := by have ne : i.val≠n.val := fun e => ie (Fin.ext e); omega
    simp only [grow,eq,↓reduceIte,show i.val≠n.val from fun e => ie (Fin.ext e),look i h,decide_eq_true_eq]
    exact G.adj_comm ..
  have ine : i.val≠n.val := fun e => ie (Fin.ext e)
  have jne : j.val≠n.val := fun e => je (Fin.ext e)
  simpa only [grow,eq,ine,jne,↓reduceIte] using fits i j (by omega) (by omega)

private theorem right_volume (D : Finset V) (f : Label ↪ V) (cover : univ.map f=D)
    (b : Matrix) (fits : Fits G f 6 b) : volume b=2*edgesOn G D := by
  classical
  have row (i : Label) : (univ.filter fun j : Label => b i j).map f=mask G D (f i) := by
    ext v
    constructor
    · intro m; obtain ⟨j,jm,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((fits i j i.isLt j.isLt).mpr (mem_filter.mp jm).2),
        cover ▸ mem_map_of_mem _ (mem_univ _)⟩
    · intro m; obtain ⟨fv,vd⟩ := mem_inter.mp m
      obtain ⟨j,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(fits i j i.isLt j.isLt).mp ((G.mem_neighborFinset _ _).mp fv)⟩,rfl⟩
  have vol : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have e := sum_map univ f (fun x => (mask G D x).card)
  rw [cover] at e
  exact (sum_congr rfl (fun i _ => (card_map ..).symm.trans (congrArg card (row i)))).trans (e.symm.trans vol)

private theorem step (D : Finset V) (tri : G.CliqueFree 3)
    (n : Label) (six : n.val=5 → edgesOn G D=6) (k : Fin (width n)) (f : Label ↪ V) (cover : univ.map f=D)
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
    have full : Fits G f 6 (grow n (word n k) r) := by simpa only [nn] using h
    have val := right_volume G D f cover _ full
    have cnt := six nn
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
    let e := rename p
    let g := e.toEmbedding.trans f
    have same : univ.map g=D := by
      rw [←cover]; ext v
      simp only [mem_map,mem_univ,true_and]
      exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => ⟨e.symm i,by simpa [g] using hi⟩⟩
    refine ⟨g,⟨l,index⟩,same,?_⟩
    intro i j hi hj
    exact (h (e i) (e j) (front i hi) (front j hj)).trans ((rel i j hi hj) ▸ Iff.rfl)

private theorem label_prefix (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∀ n : Nat, n≤6 → (n=6 → edgesOn G D=6) → ∃ (f : Label ↪ V) (k : Fin (width n)),
      univ.map f=D ∧ Fits G f n (adjacent (word n k)) := by
  classical
  intro n hn six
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
    obtain ⟨f,k,cover,h⟩ := ih (by omega) (fun h => by omega)
    exact step G D tri ⟨n,by omega⟩ (fun h => six (by change n=5 at h; omega)) k f cover h

/-- Label five vertices by one of the fourteen triangle-free prefixes.
The last vertex is specified by its five adjacency bits. -/
theorem five_and_one (D : Finset V) (dc : D.card=6) (tri : G.CliqueFree 3) :
    ∃ (k : Fin 14) (r : Fin 32) (f : Label ↪ V), univ.map f=D ∧
      ∀ i j,G.Adj (f i) (f j) ↔ grow 5 (word 5 k) r i j=true := by
  obtain ⟨f,k,cover,h⟩ := label_prefix G D dc tri 5 (by decide) (by omega)
  obtain ⟨r,bits⟩ := extend G f (5 : Label) _ h
  exact ⟨⟨k.val,k.isLt⟩,r,f,cover,fun i j => bits i j i.isLt j.isLt⟩

/-- Every six-vertex, six-edge induced graph in a triangle-free graph is
one of the seven labelled cores in SixCoreShapes16. -/
theorem classify (D : Finset V) (dc : D.card=6) (six : edgesOn G D=6) (tri : G.CliqueFree 3) :
    ∃ (k : Fin 7) (f : Label ↪ V),univ.map f=D ∧ ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbours k i := by
  classical
  obtain ⟨f,k,cover,h⟩ := label_prefix G D dc tri 6 (by decide) (fun _ => six)
  let l : Fin 7 := ⟨k.val,k.isLt⟩
  refine ⟨l,f,cover,?_⟩
  intro i j
  have q := h i j i.isLt j.isLt
  rw [show adjacent (word 6 k) i j=decide (j∈neighbours l i) from SixOrbitCheck16.final_words l i j] at q
  simpa only [decide_eq_true_eq] using q

#print axioms five_and_one
#print axioms classify
end Erdos23AdjacentNine.SixCoreOrbit16
