import PairCuts

/-! A complete bipartite residual component whose marked vertex belongs
to the part of size three. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame
  independent_zero volume_union FiveHighParts.induced_volume from AdjacentNine
open private PairCut.width PairCut.count_rows from PairCuts
open private price_isolates save_edge root_counts from SixDoubleStar
open private neighborhood_antichain from BicliqueIsolates
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The marked K₂,₃ with the marked seven in the part of size three has a
cut losing at most seventeen edges. Label 4 is the third residual isolate. -/
theorem adjacent_sevens_six_large_part_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∀ z∈F,∀ y∈F,z≠y → G.neighborFinset z∩F=∅ → G.neighborFinset z=G.neighborFinset y →
    ∀ f : Fin 6 ↪ V,univ.image f=F\{z,y} → G.degree (f 5)=7 →
    (∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape 1 i j=true) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size z zf y yf _zy iso twins f range dq reads
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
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
  have iz (x) (xm : x∈({z,y} : Finset V)) : J x=∅ := by
    rcases mem_insert.mp xm with e|e
    · exact e ▸ iso
    · change G.neighborFinset x∩F=∅
      rw [mem_singleton.mp e,←twins,iso]
  have isolated (x) (xm : x∈({z,y} : Finset V)) (i) (im : i∈F) (xi : G.Adj x i) : False :=
    (notMem_empty i) (iz x xm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xi,im⟩ : i∈J x))
  have labels (x) (xf : x∈F) : x∈({z,y}:Finset V) ∨ ∃ i,f i=x := by
    by_cases xm : x∈({z,y}:Finset V)
    · exact Or.inl xm
    · obtain ⟨i,_,eq⟩ := mem_image.mp (range.symm ▸ mem_sdiff.mpr ⟨xf,xm⟩ : x∈univ.image f)
      exact Or.inr ⟨i,eq⟩
  have weights := PairCut.count_rows G f range isolated degrees frame.2.2.1
    (show Disjoint C F from disjoint_compl_right.mono_left sdiff_subset) reads
  have w0 : (W (f 0)).card=5 := (weights 0).trans (by decide)
  have w2 : (W (f 2)).card=6 := (weights 2).trans (by decide)
  have w5 : (W (f 5)).card=5 := (weights 5).trans (by decide)
  have sameJ : J (f 5)⊆J (f 2) := by
    intro x xm
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    rcases labels x (mem_inter.mp xm).2 with h|⟨j,rfl⟩
    · exact False.elim (isolated _ h _ (inF 5) e.symm)
    · have same : ∀ j,PairCore.shape 1 5 j=true → PairCore.shape 1 2 j=true := by decide
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((reads 2 j).mpr (same _ ((reads 5 j).mp e))),inF j⟩
  have nonincl : ¬W (f 5)⊆W (f 2) := by
    intro sub
    have h5 := frame.2.2.1 _ (inF 5)
    have h2 := frame.2.2.1 _ (inF 2)
    change W (f 5)∪J (f 5)=G.neighborFinset (f 5) at h5
    change W (f 2)∪J (f 2)=G.neighborFinset (f 2) at h2
    have h := congrArg card (neighborhood_antichain G sat (h5 ▸ h2 ▸ union_subset_union sub sameJ))
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dq,degrees,if_neg (by decide)] at h
    contradiction
  let A := W (f 0)
  let B := C\A
  have ac : A.card=5 := w0
  have asub : A⊆C := inter_subset_right
  have join : A∪B=C := union_sdiff_of_subset asub
  have sep : Disjoint A B := sdiff_disjoint.symm
  have bc : B.card=7 := by change (C\A).card=7; rw [card_sdiff_of_subset asub,ac,frame.2.1]
  have free (x) : Independent G (W x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have side (j : Fin 6) (ij : PairCore.shape 1 0 j=true) : W (f j)⊆B := by
    intro x xm
    exact mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun h => Finset.disjoint_left.mp
      (mask_disjoint G sat.prop C ((reads 0 j).mpr ij)) h xm⟩
  have s2 := side 2 (by decide)
  have s5 := side 5 (by decide)
  -- W(2) misses exactly one vertex of B, and W(5) must contain it.
  have one : (B\W (f 2)).card=1 := by rw [card_sdiff_of_subset s2,bc,w2]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have em : e∈B\W (f 2) := he.symm ▸ mem_singleton_self _
  have ew : e∈W (f 5) := by
    by_contra miss
    apply nonincl
    intro i im
    by_contra off
    have ie : i=e := mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨s5 im,off⟩ : i∈{e})
    exact miss (ie ▸ im)
  have bjoin : W (f 2)∪{e}=B := he ▸ union_sdiff_of_subset s2
  have both : W (f 1)⊆A := by
    intro i im
    by_contra hole
    have ib : i∈B := mem_sdiff.mpr ⟨(mem_inter.mp im).2,hole⟩
    rcases mem_union.mp (bjoin.symm ▸ ib : i∈W (f 2)∪{e}) with m|m
    · exact Finset.disjoint_left.mp (mask_disjoint G sat.prop C ((reads 1 2).mpr (by decide))) im m
    · exact Finset.disjoint_left.mp (mask_disjoint G sat.prop C ((reads 1 5).mpr (by decide))) im (mem_singleton.mp m ▸ ew)
  have small := card_le_card (show mask G (W (f 2)) e⊆B\W (f 5) from fun j jm =>
    mem_sdiff.mpr ⟨s2 (mem_inter.mp jm).2,fun jq => free (f 5) e ew j jq ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩)
  rw [card_sdiff_of_subset s5,bc,w5] at small
  have ie : Independent G {e} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  have bv := volume_union G (W (f 2)) {e} (disjoint_singleton_right.mpr (mem_sdiff.mp em).2)
  rw [bjoin,independent_zero G _ (free _),independent_zero G _ ie,sum_singleton] at bv
  have bvol : (∑ i∈B,(mask G B i).card)≤4 := by omega
  have total := volume_union G A B sep
  have vol := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  rw [join,vol,edges,independent_zero G A (free _)] at total
  have cross : 14≤∑ i∈B,(mask G A i).card := by omega
  let L : Finset (Fin 6) := {2,3,5}
  let R : Finset (Fin 6) := {0,1}
  let X := L.image f
  let Y := R.image f
  let I := F\(X∪Y)
  have liftF (T : Finset (Fin 6)) : T.image f⊆F := by
    intro x xm
    obtain ⟨i,_,rfl⟩ := mem_image.mp xm
    exact inF i
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x xm ym
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,h⟩ := mem_image.mp ym
    exact Finset.disjoint_left.mp (show Disjoint L R by decide) im (f.injective h ▸ jm)
  have modelFree (T : Finset (Fin 6)) (tab : ∀ i∈T,∀ j∈T,PairCore.shape 1 i j=false) : Independent G (T.image f) := by
    intro x xm y ym xy
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
    have h := (reads i j).mp xy
    rw [tab i im j jm] at h
    contradiction
  have ix : Independent G X := modelFree L (by decide)
  have iy : Independent G Y := modelFree R (by decide)
  have ic : I.card=3 := by
    change (F\(X∪Y)).card=3
    rw [card_sdiff_of_subset (union_subset (liftF L) (liftF R)),frame.1,card_union_of_disjoint dis]
    change 8-((L.image f).card+(R.image f).card)=3
    rw [card_image_of_injective _ f.injective,card_image_of_injective _ f.injective]
    decide
  have off (i) (im : i∈I) (j) (jf : j∈F) (ij : G.Adj i j) : False := by
    rcases labels i (mem_sdiff.mp im).1 with m|⟨k,rfl⟩
    · exact isolated i m j jf ij
    · have outside : k∉L∪R := fun m => (mem_sdiff.mp im).2 ((mem_union.mp m).elim
        (fun h => mem_union_left Y (mem_image_of_mem f h)) (fun h => mem_union_right X (mem_image_of_mem f h)))
      have four : k=4 := (show ∀ k : Fin 6,k∉L∪R → k=4 by decide) k outside
      subst k
      rcases labels j jf with m|⟨k,rfl⟩
      · exact isolated j m _ (inF 4) ij.symm
      · exact (show ∀ k,¬PairCore.shape 1 4 k=true by decide) _ ((reads 4 k).mp ij)
  have wi (i) (im : i∈I) : (W i).card=8 := by
    have jf : i∈F := (mem_sdiff.mp im).1
    have ne : i≠f 5 := fun h => (mem_sdiff.mp im).2 (h ▸ mem_union_left Y (mem_image_of_mem f (show (5 : Fin 6)∈L by decide)))
    have j0 : J i=∅ := eq_empty_iff_forall_notMem.mpr fun j jm => off i im j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    have p := frame.2.2.1 i jf
    change W i∪J i=G.neighborFinset i at p
    rw [j0,union_empty] at p
    rw [p,G.card_neighborFinset_eq_degree,reg i jf ne]
  let price := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
  let fee (i : V) := min (mask G A i).card (mask G B i).card
  have counts := root_counts G sat.prop uv du dv A B join sep
  rw [ac] at counts
  have choices : price≤3 ∨ price=5 := by dsimp [price]; obtain ⟨_,_,_⟩ := counts; omega
  have fees (n : ℕ) (each : ∀ i∈I,fee i≤n) : (∑ i∈I,fee i)≤3*n := by
    have hle := sum_le_sum each
    simpa only [sum_const,ic,Nat.nsmul_eq_mul] using hle
  have budget : (∑ i∈I,fee i)+price≤15 := by
    rcases choices with low|high
    · have h := fees 4 fun i im => by
        have k := mask_add G i A B sep
        rw [join,wi i im] at k
        dsimp [fee]; omega
      omega
    · have h := fees 3 fun i im => by
        have k := save_edge G sat.prop uv du dv A B join sep ac bc cross i (join ▸ wi i im)
        change price+fee i≤8 at k
        omega
      omega
  have chooseX (i) (m : i∈X) : W i⊆B := by
    obtain ⟨j,jm,rfl⟩ := mem_image.mp m
    exact side j ((show ∀ j∈L,PairCore.shape 1 0 j=true by decide) j jm)
  have chooseY (i) (m : i∈Y) : W i⊆A := by
    obtain ⟨j,jm,rfl⟩ := mem_image.mp m
    rcases (show j=0 ∨ j=1 by simpa [R] using jm) with rfl|rfl
    · exact Subset.rfl
    · exact both
  have zero (D E Z : Finset V) (dc : D⊆C) (de : Disjoint D E) (inE : ∀ i∈Z,W i⊆E) :
      (∑ i∈Z,(mask G D i).card)=0 := sum_eq_zero fun i im => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
        Finset.disjoint_left.mp de (mem_inter.mp jm).2 (inE i im (mem_inter.mpr ⟨(mem_inter.mp jm).1,dc (mem_inter.mp jm).2⟩)))
  obtain ⟨c,h⟩ := price_isolates G uv A B X Y join sep (union_subset (liftF L) (liftF R)) dis ix iy off
  rw [zero A B X asub sep chooseX,zero B A Y sdiff_subset sep.symm chooseY,independent_zero G A (free _)] at h
  change lossOn G univ c=0+_+2*(0+0+(∑ i∈I,fee i)+price) at h
  exact bad ⟨c,by omega⟩

#print axioms adjacent_sevens_six_large_part_cut_86

/-- In an obstruction with six residual edges the only remaining model is
a square with both leaves attached opposite the marked vertex. -/
theorem adjacent_sevens_six_opposite_leaves_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ z∈F,∃ y∈F,z≠y ∧ G.neighborFinset z∩F=∅ ∧ G.neighborFinset z=G.neighborFinset y ∧
    ∃ f : Fin 6 ↪ V,univ.image f=F\{z,y} ∧ G.degree (f 5)=7 ∧
      ∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape 3 i j=true := by
  classical
  intro F size
  obtain ⟨z,zf,y,yf,zy,iso,twins,k,h,f,range,dq,reads⟩ :=
    adjacent_sevens_six_two_pair_shapes_86 G sat order mass cap uv du dv bad size
  rcases h with rfl|rfl
  · exact False.elim (bad (adjacent_sevens_six_large_part_cut_86 G sat order mass cap uv du dv size
      z zf y yf zy iso twins f range dq reads))
  · exact ⟨z,zf,y,yf,zy,iso,twins,f,range,dq,reads⟩

#print axioms adjacent_sevens_six_opposite_leaves_86
end Erdos23AdjacentNine
