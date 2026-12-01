import PairIsolates

/-! Two adjacent residual vertices of central width six determine a
bipartition of the twelve central vertices in three of the five models. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame Independent independent_zero from AdjacentNine
open private price_isolates from SixDoubleStar
open private root_profile from FourMarked

namespace PairCut
private def model : Fin 3 → Fin 5 := ![0,2,4]
private def pivot : Fin 3 → Fin 6 := ![1,4,0]
private def other : Fin 3 → Fin 6 := ![2,2,2]
private def leftSide : Fin 3 → Finset (Fin 6) := ![{0,1},{0,1,4},{0,1,4}]
private def width (k : Fin 5) (i : Fin 6) : ℕ :=
  (if i=5 then 7 else 8) - (univ.filter fun j => PairCore.shape k i j=true).card

private theorem anchors : ∀ t,width (model t) (pivot t)=6 ∧ width (model t) (other t)=6 ∧
    PairCore.shape (model t) (pivot t) (other t)=true := by decide
private theorem bipartite : ∀ t i j,PairCore.shape (model t) i j=true →
    ¬ (i∈leftSide t ↔ j∈leftSide t) := by decide

-- Each edge gives two capacity inequalities, one on either central side.
private theorem spill (t : Fin 3) (a b : Fin 6 → ℕ)
    (rows : ∀ i,a i+b i=width (model t) i)
    (edge : ∀ i j,PairCore.shape (model t) i j=true → a i+a j≤6 ∧ b i+b j≤6)
    (anchor : a (pivot t)=6) :
    (∑ i∈(leftSide t)ᶜ,a i)+(∑ i∈leftSide t,b i)≤4 := by
  fin_cases t
  · change a 1=6 at anchor
    have w0 : a 0+b 0=4 := (rows 0).trans (by decide)
    have w1 : a 1+b 1=6 := (rows 1).trans (by decide)
    have w2 : a 2+b 2=6 := (rows 2).trans (by decide)
    have w3 : a 3+b 3=7 := (rows 3).trans (by decide)
    have w4 : a 4+b 4=7 := (rows 4).trans (by decide)
    have w5 : a 5+b 5=5 := (rows 5).trans (by decide)
    obtain ⟨ha12,hb12⟩ := edge 1 2 (by decide)
    obtain ⟨ha02,hb02⟩ := edge 0 2 (by decide)
    obtain ⟨ha03,hb03⟩ := edge 0 3 (by decide)
    obtain ⟨ha04,hb04⟩ := edge 0 4 (by decide)
    obtain ⟨ha15,hb15⟩ := edge 1 5 (by decide)
    change (∑ i∈(leftSide 0)ᶜ,a i)+(∑ i∈leftSide 0,b i)≤4
    rw [show (leftSide 0)ᶜ={2,3,4,5} by decide,show leftSide 0={0,1} by decide]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    omega
  · change a 4=6 at anchor
    have w0 : a 0+b 0=5 := (rows 0).trans (by decide)
    have w1 : a 1+b 1=7 := (rows 1).trans (by decide)
    have w2 : a 2+b 2=6 := (rows 2).trans (by decide)
    have w3 : a 3+b 3=6 := (rows 3).trans (by decide)
    have w4 : a 4+b 4=6 := (rows 4).trans (by decide)
    have w5 : a 5+b 5=5 := (rows 5).trans (by decide)
    obtain ⟨ha42,hb42⟩ := edge 4 2 (by decide)
    obtain ⟨ha43,hb43⟩ := edge 4 3 (by decide)
    obtain ⟨ha02,hb02⟩ := edge 0 2 (by decide)
    obtain ⟨ha05,hb05⟩ := edge 0 5 (by decide)
    obtain ⟨ha15,hb15⟩ := edge 1 5 (by decide)
    change (∑ i∈(leftSide 1)ᶜ,a i)+(∑ i∈leftSide 1,b i)≤4
    rw [show (leftSide 1)ᶜ={2,3,5} by decide,show leftSide 1={0,1,4} by decide]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    omega
  · change a 0=6 at anchor
    have w0 : a 0+b 0=6 := (rows 0).trans (by decide)
    have w1 : a 1+b 1=6 := (rows 1).trans (by decide)
    have w2 : a 2+b 2=6 := (rows 2).trans (by decide)
    have w3 : a 3+b 3=6 := (rows 3).trans (by decide)
    have w4 : a 4+b 4=6 := (rows 4).trans (by decide)
    have w5 : a 5+b 5=5 := (rows 5).trans (by decide)
    obtain ⟨ha02,hb02⟩ := edge 0 2 (by decide)
    obtain ⟨ha24,hb24⟩ := edge 2 4 (by decide)
    obtain ⟨ha43,hb43⟩ := edge 4 3 (by decide)
    obtain ⟨ha31,hb31⟩ := edge 3 1 (by decide)
    obtain ⟨ha05,hb05⟩ := edge 0 5 (by decide)
    change (∑ i∈(leftSide 2)ᶜ,a i)+(∑ i∈leftSide 2,b i)≤4
    rw [show (leftSide 2)ᶜ={2,3,5} by decide,show leftSide 2={0,1,4} by decide]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    omega

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem count_rows {C F : Finset V} {k : Fin 5} (f : Fin 6 ↪ V) {z y : V}
    (range : univ.image f=F\{z,y})
    (isolated : ∀ x∈({z,y} : Finset V),∀ i∈F,¬G.Adj x i)
    (degrees : ∀ i,G.degree (f i)=if i=5 then 7 else 8)
    (partition : ∀ i∈F,mask G C i∪mask G F i=G.neighborFinset i)
    (apart : Disjoint C F)
    (reads : ∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape k i j=true) :
    ∀ i,(mask G C (f i)).card=width k i := by
  classical
  have inF (i : Fin 6) : f i∈F :=
    (mem_sdiff.mp (range ▸ mem_image_of_mem f (mem_univ i) : f i∈F\{z,y})).1
  intro i
  let R := univ.filter fun j => PairCore.shape k i j=true
  have mapped : R.image f=mask G F (f i) := by
    ext x
    constructor
    · rintro m
      obtain ⟨j,jm,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((reads i j).mpr (mem_filter.mp jm).2),inF j⟩
    · intro m
      have ix := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      have xa : x∈F\{z,y} := mem_sdiff.mpr ⟨(mem_inter.mp m).2,fun h => isolated x h _ (inF i) ix.symm⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp (range.symm ▸ xa : x∈univ.image f)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(reads i j).mp ix⟩,rfl⟩
  have sum := congrArg card (partition _ (inF i))
  have d : Disjoint (mask G C (f i)) (mask G F (f i)) := apart.mono inter_subset_right inter_subset_right
  rw [card_union_of_disjoint d,
    G.card_neighborFinset_eq_degree,degrees,←mapped,card_image_of_injective _ f.injective] at sum
  change _=(if i=5 then 7 else 8)-R.card
  omega

-- Place the vertices from opposite model classes on opposite sides, then
-- give each residual isolate the cheaper of its two available colors.
private theorem extend {u v : V} (uv : G.Adj u v) (t : Fin 3) (f : Fin 6 ↪ V) {z y : V}
    (A B : Finset V) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    z∈F → y∈F → z≠y → univ.image f=F\{z,y} →
    (∀ x∈({z,y} : Finset V),∀ i∈F,¬G.Adj x i) →
    (∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape (model t) i j=true) →
    A∪B=C → Disjoint A B → Independent G A → Independent G B →
    let a (i : V) := (mask G A i).card
    let b (i : V) := (mask G B i).card
    (∑ i∈(leftSide t)ᶜ,a (f i))+(∑ i∈leftSide t,b (f i))≤4 →
    min (a z) (b z)≤4 → min (a y) (b y)≤4 →
    min (a u+b v) (a v+b u)≤4 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F C zf yf zy range isolated reads join sep ia ib a b cost cz cy root
  let L := leftSide t
  let X := Lᶜ.image f
  let Y := L.image f
  have total : X∪Y=F\{z,y} := by
    change Lᶜ.image f∪L.image f=_
    rw [←image_union,show Lᶜ∪L=univ from by ext i; simp only [mem_union,mem_compl,mem_univ,iff_true]; exact (Classical.em _).symm,range]
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x xm ym
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,eq⟩ := mem_image.mp ym
    exact (mem_compl.mp im) (f.injective eq ▸ jm)
  have free (S : Finset (Fin 6)) (same : ∀ i∈S,∀ j∈S,(i∈L ↔ j∈L)) : Independent G (S.image f) := by
    intro x xm y ym xy
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
    exact bipartite t i j ((reads i j).mp xy) (same i im j jm)
  have ix : Independent G X := free Lᶜ fun _ i _ j => iff_of_false (mem_compl.mp i) (mem_compl.mp j)
  have iy : Independent G Y := free L fun _ i _ j => iff_of_true i j
  have rem : F\(X∪Y)={z,y} := by
    rw [total,Finset.sdiff_sdiff_eq_self (show ({z,y} : Finset V)⊆F from insert_subset zf (singleton_subset_iff.mpr yf))]
  obtain ⟨c,h⟩ := price_isolates G uv A B X Y join sep (total ▸ sdiff_subset) dis ix iy
    (fun i im => isolated i (rem ▸ im))
  rw [independent_zero G A ia,independent_zero G B ib,rem,sum_insert (by simpa using zy),sum_singleton] at h
  change lossOn G univ c=0+0+2*((∑ i∈Lᶜ.image f,a i)+(∑ i∈L.image f,b i)+_+_) at h
  rw [sum_image f.injective.injOn,sum_image f.injective.injOn] at h
  change (∑ i∈Lᶜ,a (f i))+(∑ i∈L,b (f i))≤4 at cost
  change lossOn G univ c=0+0+2*((∑ i∈Lᶜ,a (f i))+(∑ i∈L,b (f i))+
    (min (a z) (b z)+min (a y) (b y))+min (a u+b v) (a v+b u)) at h
  exact ⟨c,by omega⟩

end PairCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The required cut exists in three residual models, including the six-cycle. -/
theorem adjacent_sevens_six_tight_pair_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∀ z∈F,∀ y∈F,z≠y → G.neighborFinset z∩F=∅ → G.neighborFinset z=G.neighborFinset y →
    ∀ k : Fin 5,k=0 ∨ k=2 ∨ k=4 → ∀ f : Fin 6 ↪ V,univ.image f=F\{z,y} → G.degree (f 5)=7 →
    (∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape k i j=true) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size z zf y yf zy iso twins k cases f range dq reads
  have index : ∃ t,PairCut.model t=k := by
    rcases cases with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  obtain ⟨t,rfl⟩ := index
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  obtain ⟨edges,⟨q,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have loc (i : Fin 6) : f i∈F\{z,y} := range ▸ mem_image_of_mem f (mem_univ i)
  have inF (i : Fin 6) : f i∈F := (mem_sdiff.mp (loc i)).1
  have eq : f 5=q := by by_contra ne; have := reg _ (inF 5) ne; omega
  subst q
  have degrees (i : Fin 6) : G.degree (f i)=if i=5 then 7 else 8 := by
    split_ifs with h
    · exact h ▸ dq
    · exact reg _ (inF i) fun e => h (f.injective e)
  have iso' (x) (xm : x∈({z,y} : Finset V)) : G.neighborFinset x∩F=∅ := by
    rcases mem_insert.mp xm with e|e
    · exact e ▸ iso
    · rw [mem_singleton.mp e,←twins,iso]
  have isolated (x) (xm : x∈({z,y} : Finset V)) (i) (im : i∈F) (xi : G.Adj x i) : False :=
    (notMem_empty i) (iso' x xm ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xi,im⟩)
  have apart : Disjoint C F := disjoint_compl_right.mono_left sdiff_subset
  have weights := PairCut.count_rows G f range isolated degrees frame.2.2.1 apart reads
  let p := PairCut.pivot t
  let r := PairCut.other t
  let A := W (f p)
  let B := W (f r)
  obtain ⟨pw,rw',pr⟩ := PairCut.anchors t
  have ac : A.card=6 := (weights p).trans pw
  have bc : B.card=6 := (weights r).trans rw'
  have sep : Disjoint A B := mask_disjoint G sat.prop C ((reads p r).mpr pr)
  have join : A∪B=C := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) (by
    rw [card_union_of_disjoint sep,ac,bc]; exact frame.2.1.le)
  have indep (x) : Independent G (W x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  let a (i : V) := (mask G A i).card
  let b (i : V) := (mask G B i).card
  have add (i) : a i+b i=(W i).card := (mask_add G i A B sep).symm.trans (congrArg (fun S => (mask G S i).card) join)
  have limit (S : Finset V) (s : S.card=6) (i j) (ij : G.Adj i j) :
      (mask G S i).card+(mask G S j).card≤6 := by
    rw [←card_union_of_disjoint (mask_disjoint G sat.prop S ij),←s]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have anchor : a (f p)=6 := by
    change (G.neighborFinset (f p)∩A).card=6
    rw [inter_eq_right.mpr (show A⊆G.neighborFinset (f p) from inter_subset_left),ac]
  have cost := PairCut.spill t (fun i => a (f i)) (fun i => b (f i))
    (fun i => (add (f i)).trans (weights i))
    (fun i j h => ⟨limit A ac _ _ ((reads i j).mpr h),limit B bc _ _ ((reads i j).mpr h)⟩) anchor
  have fee (i : V) : min (a i) (b i)≤4 := by
    have h := add i
    have le := card_le_card (show W i⊆G.neighborFinset i from inter_subset_left)
    rw [G.card_neighborFinset_eq_degree] at le
    have bound := cap i
    omega
  have dz : G.degree z=8 := reg _ zf (fun e => (mem_sdiff.mp (loc 5)).2 (e ▸ mem_insert_self ..))
  have zrow := frame.2.2.1 z zf
  change W z∪(G.neighborFinset z∩F)=G.neighborFinset z at zrow
  rw [iso,union_empty] at zrow
  have wz : (W z).card=8 := by rw [zrow,G.card_neighborFinset_eq_degree,dz]
  have profile := (root_profile G sat.prop uv du dv A B join sep (indep _) (indep _) (Or.inr ac) edges z wz).2 ac
  have root : min (a u+b v) (a v+b u)≤4 := profile.elim (fun h => h.trans (by decide)) And.left
  exact bad (PairCut.extend G uv t f A B zf yf zy range isolated reads join sep (indep _) (indep _)
    cost (fee z) (fee y) root)

#print axioms adjacent_sevens_six_tight_pair_cut_86

/-- Of the five possible marked six-vertex graphs only models 1 and 3
can remain in a putative obstruction. -/
theorem adjacent_sevens_six_two_pair_shapes_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ z∈F,∃ y∈F,z≠y ∧ G.neighborFinset z∩F=∅ ∧ G.neighborFinset z=G.neighborFinset y ∧
    ∃ k : Fin 5,(k=1 ∨ k=3) ∧ ∃ f : Fin 6 ↪ V,univ.image f=F\{z,y} ∧ G.degree (f 5)=7 ∧
      ∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape k i j=true := by
  classical
  intro F size
  obtain ⟨z,zf,y,yf,zy,iso,twins,k,f,range,dq,reads⟩ :=
    adjacent_sevens_six_five_pair_shapes_86 G sat order mass cap uv du dv bad size
  by_cases h : k=1 ∨ k=3
  · exact ⟨z,zf,y,yf,zy,iso,twins,k,h,f,range,dq,reads⟩
  · have split : ∀ j : Fin 5,¬(j=1 ∨ j=3) → j=0 ∨ j=2 ∨ j=4 := by decide
    exact False.elim (bad (adjacent_sevens_six_tight_pair_cut_86 G sat order mass cap uv du dv size
      z zf y yf zy iso twins k (split k h) f range dq reads))

#print axioms adjacent_sevens_six_two_pair_shapes_86

end Erdos23AdjacentNine
