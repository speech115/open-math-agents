import SingleEdgeCut

/-! Degree-nine roots at 86 edges, using independent switches across their neighbourhood. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.TwoHigh86
open private Independent mask mask_disjoint internal_sum neighbor_independent transfer
  equal_of_neighbor_subset high_twins_eq from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With at most two high vertices, failure forces exactly two twins. In the eleven
remaining vertices outside their common neighbourhood, the number of five-attachments
equals four plus the outside deficit plus the number of three-attachments. -/
theorem twin_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let L := Sᶜ.filter fun x => n x=3
    let X := Sᶜ.filter fun x => n x=5
    let rem := ∑ x∈Sᶜ, (8-G.degree x)
    A.card=2 ∧ (∀ b∈A,G.neighborFinset b=S) ∧ rem≤2 ∧
      (∀ x∈Sᶜ, x∉A → 3≤n x ∧ n x≤5) ∧ X.card=4+rem+L.card ∧
      L.card≤2 ∧ (∀ x∈L,∀ y∈L,x≠y → G.Adj x y) ∧ (∀ x∈L,rem=8-G.degree x) := by
  classical
  intro A S n L X rem
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S,G.degree x
  let C := A.filter fun x => G.neighborFinset x=S
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  change A.card≤2 at few
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  change (∑ x,δ x)=A.card+4 at total
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have co : Sᶜ.card=13 := by rw [card_compl,order,nine]
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun h => ia a ha x (mem_filter.mpr ⟨mem_univ _,h⟩) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have balance : rem+68=A.card+w := by
    have part := sum_add_sum_compl S δ
    have h := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
    change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at h
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at h
    change _+rem=_ at part
    change _+w=_ at h
    omega
  have weight (I : Finset V) (hi : Independent G I) : (∑ x∈I,G.degree x)≤68 := by
    have eq := independent_identity G I hi
    have fail : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
    omega
  have wcap : w≤68 := weight S ind
  have small : rem≤2 := by omega
  have gain (T : Finset V) (out : T⊆Sᶜ) (it : Independent G T) :
      8*T.card+rem≤A.card+2*(∑ x∈T,n x)+(∑ x∈T,δ x) := by
    have e := transfer G S T (disjoint_left.mpr fun x hx tx => (mem_compl.mp (out tx)) hx) ind it
    have fail : 34<lossOn G univ (fun x => decide (x∈S∪T)) := by by_contra! h; exact bad ⟨_,h⟩
    change _+2*(w+_)=2*G.edgeFinset.card+4*(∑ x∈T,n x) at e
    have floor := sum_le_sum (s:=T) fun x _ => show 8≤G.degree x+δ x by dsimp [δ]; omega
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
    omega
  have one (x) (ox : x∈Sᶜ) : 8+rem≤A.card+2*n x+δ x := by
    have h := gain {x} (singleton_subset_iff.mpr ox) (fun u hu v hv => by
      simpa only [mem_singleton.mp hu,mem_singleton.mp hv] using G.loopless.irrefl x)
    simpa using h
  have dsub (T : Finset V) (out : T⊆Sᶜ) : (∑ x∈T,δ x)≤rem := sum_le_sum_of_subset out
  have dlo (x) (ox : x∈Sᶜ) : δ x≤rem := single_le_sum (fun _ _ => Nat.zero_le _) ox
  have lower (x) (ox : x∈Sᶜ) : 3≤n x := by have := one x ox; have := dlo x ox; omega
  have exhausted (y) (hy : y∈L) : rem=δ y := by
    have oy := (mem_filter.mp hy).1
    have ny : n y=3 := (mem_filter.mp hy).2
    have := one y oy; have := dlo y oy; omega
  have pair {x y : V} (xy : G.Adj x y) : n x+n y≤9 := by
    have sub : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at h
  have upper (x) (ox : x∈Sᶜ) (ne : G.neighborFinset x≠S) : n x≤5 := by
    by_contra! big
    let T := G.neighborFinset x \ S
    have out : T⊆Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have it : Independent G T := fun u hu v hv =>
      neighbor_independent G sat.prop x u v (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
    have ns : ¬G.neighborFinset x⊆S := fun h => ne (equal_of_neighbor_subset G sat h)
    obtain ⟨y,ny,sy⟩ := not_subset.mp ns
    have yt : y∈T := mem_sdiff.mpr ⟨ny,sy⟩
    have each (z) (hz : z∈T) : n z=3 := by
      have := lower z (out hz); have := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1); omega
    have h := gain T out it
    rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul] at h
    have := dsub T out
    have pos := card_pos.mpr (show T.Nonempty from ⟨y,yt⟩)
    have nx := pair ((G.mem_neighborFinset _ _).mp ny)
    have three := each y yt
    have deg := card_sdiff_add_card_inter (G.neighborFinset x) S
    change T.card+n x=_ at deg
    rw [G.card_neighborFinset_eq_degree] at deg
    have dx : G.degree x=7 := by omega
    have dy := exhausted y (mem_filter.mpr ⟨out yt,three⟩)
    have xy := ((G.mem_neighborFinset _ _).mp ny).ne
    have both := dsub {x,y} (insert_subset ox (singleton_subset_iff.mpr (out yt)))
    rw [sum_pair xy,show δ x=1 by simp [δ,dx]] at both
    omega
  have inc := internal_sum G Sᶜ S
  have row (x) (hx : x∈S) : (mask G Sᶜ x).card=G.degree x := by
    have ns : G.neighborFinset x⊆Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x hx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x∈Sᶜ,n x)=w at inc
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x=S)=C :=
    high_twins_eq G ia (fun x => by simp [A]) ha
  have tally (x) (hx : x∈Sᶜ) : n x+(if n x=3 then 1 else 0)=
      4+(if n x=5 then 1 else 0)+(if G.neighborFinset x=S then 5 else 0) := by
    by_cases eq : G.neighborFinset x=S
    · have v : n x=9 := by simp [n,eq,nine]
      simp [eq,v]
    · have lo := lower x hx; have hi := upper x hx eq
      rcases (show n x=3 ∨ n x=4 ∨ n x=5 by omega) with e|e|e <;> simp [eq,e]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,co,sum_ite,mul_zero,add_zero,eqC] at count
  change w+L.card=13*4+X.card+C.card*5 at count
  have ix : Independent G X := by
    intro x hx y hy xy
    have ex : n x=5 := (mem_filter.mp hx).2
    have ey : n y=5 := (mem_filter.mp hy).2
    have := pair xy; omega
  have floor := sum_le_sum (s:=X) fun x _ => show 8≤G.degree x+δ x by dsimp [δ]; omega
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have := weight X ix
  have := dsub X (filter_subset _ _)
  have ca := card_le_card (show C⊆A from filter_subset _ _)
  have k : A.card=2 := by omega
  have cc : C.card=2 := by omega
  have allC : C=A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have twins (b) (hb : b∈A) : G.neighborFinset b=S := (mem_filter.mp (allC ▸ hb : b∈C)).2
  have clique (x) (hx : x∈L) (y) (hy : y∈L) (ne : x≠y) : G.Adj x y := by
    by_contra no
    let T : Finset V := {x,y}
    have out : T⊆Sᶜ := insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1)
    have it : Independent G T := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|h'
      · exact G.loopless.irrefl _
      · simpa only [mem_singleton.mp h'] using no
      · simp only [mem_singleton.mp h]; exact fun e => no e.symm
      · simp only [mem_singleton.mp h,mem_singleton.mp h']; exact G.loopless.irrefl _
    have t := gain T out it
    have bound := dsub T out
    have nx : n x=3 := (mem_filter.mp hx).2
    have ny : n y=3 := (mem_filter.mp hy).2
    simp only [T,card_pair ne,sum_pair ne,nx,ny] at t bound
    omega
  have lcap : L.card≤2 := by
    by_contra! h
    obtain ⟨U,ul,u3⟩ := exists_subset_card_eq (show 3≤L.card by omega)
    exact sat.prop U ⟨fun x hx y hy ne => clique x (ul hx) y (ul hy) ne,u3⟩
  refine ⟨k,twins,small,?_,by omega,lcap,clique,exhausted⟩
  intro x ox notHigh
  apply And.intro (lower x ox)
  apply upper x ox
  intro eq
  apply notHigh
  exact mem_filter.mpr ⟨mem_univ _, (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card eq).trans nine)⟩

#print axioms twin_profile

/-- The seventeen-edge deletion bound holds at 86 edges if there is at most one
vertex of degree nine and every other vertex has degree at most eight. -/
theorem at_most_one_nine (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨pos,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(univ.filter fun x => G.degree x=9).card by omega)
  have h := (twin_profile G sat order mass cap (by omega) bad a (mem_filter.mp ha).2).1
  omega

#print axioms at_most_one_nine
open private loss_by_sides independent_zero FiveHighParts.induced_volume from AdjacentNine

/-- The graph left after removing the two high twins and their common neighbourhood
has eleven vertices, independence number six, and exactly twenty minus the outside
deficit edges. The three-attachments and the outside deficit together total at most two. -/
theorem eleven_vertex_residual (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let B := Sᶜ \ A
    let d := ∑ x∈Sᶜ,(8-G.degree x)
    let L := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=3
    B.card=11 ∧ (G.induce (B : Set V)).edgeFinset.card+d=20 ∧ L.card+d≤2 ∧
      (∀ I⊆B,(∀ x∈I,∀ y∈I,¬G.Adj x y) → I.card≤6) ∧
      (∃ I⊆B,I.card=6 ∧ ∀ x∈I,∀ y∈I,¬G.Adj x y) := by
  classical
  intro A S B d L
  let X := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=5
  obtain ⟨two,twins,small,_,five,_,_,_⟩ := twin_profile G sat order mass cap few bad a da
  change A.card=2 at two
  change ∀ z∈A,G.neighborFinset z=S at twins
  change d≤2 at small
  change X.card=4+d+L.card at five
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  let δ (x : V) := 8-G.degree x
  change (∑ x,δ x)=A.card+4 at total
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have asub : A⊆Sᶜ := fun x hx => mem_compl.mpr fun sx => ia a ha x hx ((G.mem_neighborFinset _ _).mp sx)
  have split : A∪B=Sᶜ := union_sdiff_of_subset asub
  have sep : Disjoint A B := disjoint_left.mpr fun _ ax bx => (mem_sdiff.mp bx).2 ax
  have sz : B.card=11 := by rw [show B=Sᶜ\A from rfl,card_sdiff_of_subset asub,card_compl,order,nine,two]
  have nonadj (x) (hx : x∈A) (y) (hy : y∈Sᶜ) : ¬G.Adj x y := fun adj =>
    (mem_compl.mp hy) (twins x hx ▸ (G.mem_neighborFinset _ _).mpr adj)
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun e => (mem_compl.mp (asub (mem_filter.mpr ⟨mem_univ _,e⟩))) hx
    have := cap x; omega
  have sums := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
  change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at sums
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at sums
  have part := sum_add_sum_compl S δ
  change _+d=_ at part
  have w : (∑ x∈S,G.degree x)=66+d := by omega
  have residualEdges : (G.induce (B : Set V)).edgeFinset.card+d=20 := by
    have noA (x) (hx : x∈A) : (mask G Sᶜ x).card=0 := by simp [mask,twins x hx]
    have onlyB (x) (hx : x∈B) : mask G Sᶜ x=mask G B x := by
      apply Subset.antisymm _ (fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_sdiff.mp (mem_inter.mp hy).2).1⟩)
      intro y hy
      obtain ⟨ny,oy⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨ny,mem_sdiff.mpr ⟨oy,fun ay => nonadj y ay x (mem_sdiff.mp hx).1 ((G.mem_neighborFinset _ _).mp ny).symm⟩⟩
    have z := loss_by_sides G S
    rw [independent_zero G S ind,zero_add] at z
    conv at z => rhs; arg 1; rw [← split]
    rw [sum_union sep,sum_eq_zero noA,zero_add,sum_congr rfl (fun x hx => congrArg Finset.card (onlyB x hx))] at z
    have vol := FiveHighParts.induced_volume G B
    change (∑ x∈B,(mask G B x).card)=2*(G.induce (B : Set V)).edgeFinset.card at vol
    have e := independent_identity G S ind
    omega
  have bound (I : Finset V) (ib : I⊆B) (ii : Independent G I) : I.card≤6 := by
    have out : I⊆Sᶜ := ib.trans sdiff_subset
    have independent : Independent G (A∪I) := by
      intro x hx y hy
      rcases mem_union.mp hx with ax|ix <;> rcases mem_union.mp hy with ay|iy
      · exact ia x ax y ay
      · exact nonadj x ax y (out iy)
      · exact fun e => nonadj y ay x (out ix) e.symm
      · exact ii x ix y iy
    have eq := independent_identity G _ independent
    have fail : 34<lossOn G univ (fun x => decide (x∈A∪I)) := by by_contra! h; exact bad ⟨_,h⟩
    rw [sum_union (sep.mono_right ib),sum_congr (s₁:=A) rfl (fun _ hx => (mem_filter.mp hx).2),
      sum_const,Nat.nsmul_eq_mul,two] at eq
    have floor := sum_le_sum (s:=I) fun x _ => show 8≤G.degree x+δ x by dsimp [δ]; omega
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
    have ds : (∑ x∈I,δ x)≤d := sum_le_sum_of_subset out
    omega
  have xb : X⊆B := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro ax
    have h := (mem_filter.mp hx).2
    simp [twins x ax,nine] at h
  have ix : Independent G X := by
    intro x hx y hy xy
    have sub : mask G S x ∪ mask G S y⊆S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at h
    change (G.neighborFinset x∩S).card+(G.neighborFinset y∩S).card≤9 at h
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at h
    omega
  have := bound X xb ix
  refine ⟨sz,residualEdges,by omega,bound,?_⟩
  obtain ⟨s,hs,ds⟩ : ∃ s∈S,G.degree s=8 := by
    by_contra! h
    have q := sum_le_sum (s:=S) fun x hx => show G.degree x≤7 by have := capS x hx; have := h x hx; omega
    rw [sum_const,Nat.nsmul_eq_mul,nine,w] at q
    omega
  have inc : A⊆G.neighborFinset s := fun x hx => (G.mem_neighborFinset _ _).mpr
    (((G.mem_neighborFinset _ _).mp (twins x hx ▸ hs : s∈G.neighborFinset x)).symm)
  refine ⟨G.neighborFinset s\A,?_,?_,?_⟩
  · intro x hx
    refine mem_sdiff.mpr ⟨mem_compl.mpr fun sx => ind s hs x sx ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1),(mem_sdiff.mp hx).2⟩
  · rw [card_sdiff_of_subset inc,G.card_neighborFinset_eq_degree,ds,two]
  · exact fun x hx y hy => neighbor_independent G sat.prop s x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1

#print axioms eleven_vertex_residual

end Erdos23AdjacentNine.TwoHigh86
