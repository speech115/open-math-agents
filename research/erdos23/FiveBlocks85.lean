import TwinRest85

/-! The weighted triangle-free quotient with class sizes two, two, three, three, three. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveBlocks85

abbrev Label := Fin 5
abbrev Mask := Fin 32

def weight (i : Label) : ℕ := if i<2 then 2 else 3

private def bit (s : Mask) (i : Label) : Bool := s.val.testBit i.val

private def pack (f : Label → Bool) : Mask :=
  ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat + 16*(f 4).toNat,by
    have small (b : Bool) : b.toNat≤1 := by cases b <;> decide
    have := small (f 0); have := small (f 1); have := small (f 2); have := small (f 3); have := small (f 4); omega⟩

private theorem decode_pack (f : Label → Bool) : bit (pack f)=f := by
  have finite : ∀ a b c d e : Bool, ∀ i : Label,
      bit (pack ![a,b,c,d,e]) i=(![a,b,c,d,e] : Label → Bool) i := by decide
  have eq : (![f 0,f 1,f 2,f 3,f 4] : Label → Bool)=f := by funext i; fin_cases i <;> rfl
  funext i; simpa only [eq] using finite (f 0) (f 1) (f 2) (f 3) (f 4) i

/-- The two masks store the upper triangle in lexicographic order. -/
private def edges (a b : Mask) : Label → Label → Bool :=
  let p := bit a
  let q := bit b
  ![![false,p 0,p 1,p 2,p 3],![p 0,false,p 4,q 0,q 1],![p 1,p 4,false,q 2,q 3],
    ![p 2,q 0,q 2,false,q 4],![p 3,q 1,q 3,q 4,false]]

private theorem encode_edges (A : Label → Label → Bool) (symm : ∀ i j,A i j=A j i)
    (loop : ∀ i,A i i=false) : ∃ a b,edges a b=A := by
  refine ⟨pack ![A 0 1,A 0 2,A 0 3,A 0 4,A 1 2],pack ![A 1 3,A 1 4,A 2 3,A 2 4,A 3 4],?_⟩
  funext i j
  simp only [edges,decode_pack]
  fin_cases i <;> fin_cases j <;> first | rfl | exact (loop _).symm | apply symm

def subsetWeight (s : Label → Bool) : ℕ := ∑ i,if s i then weight i else 0

def volume (A : Label → Label → Bool) : ℕ := ∑ i, ∑ j, if A i j then weight i * weight j else 0

def Stable (A : Label → Label → Bool) (s : Label → Bool) : Prop :=
  ∀ i j,s i=true → s j=true → A i j=false

def Proper (A : Label → Label → Bool) (c : Label → Bool) : Prop :=
  ∀ i j,A i j=true → c i≠c j

def TriangleFree (A : Label → Label → Bool) : Prop := ∀ i j k,A i j=true → A j k=true → A i k=false

private def oneColour (c s : Label → Bool) (b : Bool) : Prop := ∀ i,s i=true → c i=b

private def patterns (A : Label → Label → Bool) (c : Mask) (k : ℕ) : Prop :=
  Proper A (bit c) ∧ ∀ s : Mask,Stable A (bit s) →
    oneColour (bit c) (bit s) true ∨ oneColour (bit c) (bit s) false ∨ subsetWeight (bit s)=k

private def Test (a b : Mask) : Prop :=
  let A := edges a b
  68≤volume A → TriangleFree A →
    (volume A=68 ∧ ∀ s : Mask,Stable A (bit s) → subsetWeight (bit s)≠4) ∨
      ∃ c : Mask, patterns A c 4 ∨ patterns A c 5

private instance (A : Label → Label → Bool) (s : Label → Bool) : Decidable (Stable A s) := by unfold Stable; infer_instance
private instance (A : Label → Label → Bool) (s : Label → Bool) : Decidable (Proper A s) := by unfold Proper; infer_instance
private instance (A : Label → Label → Bool) : Decidable (TriangleFree A) := by unfold TriangleFree; infer_instance
private instance (c s : Label → Bool) (b : Bool) : Decidable (oneColour c s b) := by unfold oneColour; infer_instance
private instance (A : Label → Label → Bool) (c : Mask) (k : ℕ) : Decidable (patterns A c k) := by unfold patterns; infer_instance

private instance decTest (a b : Mask) : Decidable (Test a b) := by
  dsimp only [Test]
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem exhaustive (a b : Mask) : Test a b := by
  fin_cases a <;> revert b <;> decide +kernel

/-- A dense weighted five-vertex graph either has volume 68 and no stable
    subset of weight four, or admits a two-colouring in which stable subsets
    meeting both colours all have the same weight. -/
theorem five_class_alternative (A : Label → Label → Bool) (symm : ∀ i j,A i j=A j i)
    (loop : ∀ i,A i i=false) (tri : TriangleFree A) (dense : 68≤volume A) :
    (volume A=68 ∧ ∀ s,Stable A s → subsetWeight s≠4) ∨
      ∃ c,Proper A c ∧ ∃ k : ℕ,∀ s,Stable A s →
        (∀ i,s i=true → c i=true) ∨ (∀ i,s i=true → c i=false) ∨ subsetWeight s=k := by
  obtain ⟨a,b,rfl⟩ := encode_edges A symm loop
  rcases exhaustive a b dense tri with ⟨v,h⟩ | ⟨c,h⟩
  · exact Or.inl ⟨v,fun s => by simpa only [decode_pack] using h (pack s)⟩
  · obtain ⟨k,hk⟩ : ∃ k : ℕ,patterns (edges a b) c k := h.elim (fun h => ⟨4,h⟩) (fun h => ⟨5,h⟩)
    exact Or.inr ⟨bit c,hk.1,k,fun s => by simpa only [decode_pack,oneColour] using hk.2 (pack s)⟩

#print axioms five_class_alternative

open scoped Classical
open private mask mask_add neighbor_independent Independent internal_sum FiveHighParts.induced_volume from AdjacentNine
open private residual_twins from TwinRest85
open private six_sevens from LargeRows85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Index the five repeated rows by two pairs followed by three triples. -/
theorem label_five_rows (R : Finset V) (five : (R.image (fun v => G.neighborFinset v)).card=5)
    (triple : ((R.image (fun v => G.neighborFinset v)).filter fun Y => (R.filter fun v => G.neighborFinset v=Y).card=3).card=3)
    (sizes : ∀ Y∈R.image (fun v => G.neighborFinset v),(R.filter fun v => G.neighborFinset v=Y).card=2 ∨
      (R.filter fun v => G.neighborFinset v=Y).card=3) :
    ∃ label : V → Label,∃ rep : Label → V,(∀ i,rep i∈R) ∧
      (∀ v∈R,G.neighborFinset v=G.neighborFinset (rep (label v))) ∧
      ∀ i,(R.filter fun v => label v=i).card=weight i := by
  classical
  let N := fun v => G.neighborFinset v
  let J := R.image N
  let F (y : Finset V) := R.filter fun v => N v=y
  let T := J.filter fun y => (F y).card=3
  let P := J\T
  have tj : T⊆J := filter_subset _ _
  have nt : T.card=3 := triple
  have np : P.card=2 := by change (J\T).card=2; rw [card_sdiff_of_subset tj,nt,show J.card=5 from five]
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp np
  obtain ⟨c,d,e,cd,ce,de,three⟩ := card_eq_three.mp nt
  let rows : Label → Finset V := ![a,b,c,d,e]
  have first (i : Label) (h : i<2) : rows i∈P := by
    rw [pair]; fin_cases i <;> simp_all [rows]
  have last (i : Label) (h : ¬i<2) : rows i∈T := by
    rw [three]; fin_cases i <;> simp_all [rows]
  have inJ (i : Label) : rows i∈J := by
    by_cases h : i<2
    · exact (mem_sdiff.mp (first i h)).1
    · exact tj (last i h)
  have cross (i j : Label) (hi : i<2) (hj : ¬j<2) : rows i≠rows j := fun eq =>
    (mem_sdiff.mp (first i hi)).2 (eq ▸ last j hj)
  have inj : Function.Injective rows := by
    intro i j h
    by_cases hi : i<2 <;> by_cases hj : j<2
    · fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd hi (by decide) | exact absurd hj (by decide)
      | exact (ab h).elim | exact (ab h.symm).elim
    · exact (cross i j hi hj h).elim
    · exact (cross j i hj hi h.symm).elim
    · fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd hi (by decide) | exact absurd hj (by decide)
      | exact (cd h).elim | exact (cd h.symm).elim | exact (ce h).elim | exact (ce h.symm).elim
      | exact (de h).elim | exact (de h.symm).elim
  have covers (y) (ym : y∈J) : ∃ i,rows i=y := by
    by_cases yt : y∈T
    · rw [three] at yt
      simp only [mem_insert,mem_singleton] at yt
      rcases yt with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · have yp : y∈P := mem_sdiff.mpr ⟨ym,yt⟩
      rw [pair] at yp; simp only [mem_insert,mem_singleton] at yp
      rcases yp with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have representatives (i) : ∃ v∈R,N v=rows i := mem_image.mp (inJ i)
  choose rep repR repN using representatives
  let label (v : V) : Label := if m : v∈R then (covers (N v) (mem_image_of_mem N m)).choose else 0
  have index (v) (vm : v∈R) : rows (label v)=N v := by
    simpa only [label,dif_pos vm] using (covers (N v) (mem_image_of_mem N vm)).choose_spec
  refine ⟨label,rep,repR,fun v m => ((index v m).symm.trans (repN _).symm),?_⟩
  intro i
  have same : (R.filter fun v => label v=i)=F (rows i) := by
    ext v; simp only [F,mem_filter]; constructor
    · rintro ⟨m,eq⟩; exact ⟨m,eq ▸ (index v m).symm⟩
    · rintro ⟨m,eq⟩; exact ⟨m,inj ((index v m).trans eq)⟩
  rw [same]
  by_cases hi : i<2
  · have ne : (F (rows i)).card≠3 := fun eq => (mem_sdiff.mp (first i hi)).2 (mem_filter.mpr ⟨inJ i,eq⟩)
    exact (show (F (rows i)).card=2 ∨ (F (rows i)).card=3 from sizes _ (inJ i)).resolve_right ne |>.trans (by simp [weight,hi])
  · exact (mem_filter.mp (last i hi)).2.trans (by simp [weight,hi])

#print axioms label_five_rows

omit [Fintype V] in
private theorem weighted_sum (R : Finset V) (label : V → Label)
    (sz : ∀ i,(R.filter fun v => label v=i).card=weight i) (f : Label → ℕ) :
    (∑ v∈R,f (label v))=∑ i,weight i*f i := by
  classical
  have decomp := sum_fiberwise_of_maps_to (s:=R) (t:=(univ : Finset Label)) (g:=label)
    (fun x _ => mem_univ (label x)) (fun v => f (label v))
  rw [←decomp]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (fun v m => congrArg f (show label v=i from (mem_filter.mp m).2)),
    sum_const,Nat.nsmul_eq_mul,sz]

private theorem row_congr {x y z : V} (eq : G.neighborFinset x=G.neighborFinset y) :
    G.Adj x z ↔ G.Adj y z := by
  rw [←G.mem_neighborFinset,←G.mem_neighborFinset,eq]

private theorem subset_count (R : Finset V) (label : V → Label)
    (sz : ∀ i,(R.filter fun v => label v=i).card=weight i)
    (l : V) (s : Label → Bool) (index : ∀ v∈R,G.Adj l v ↔ s (label v)=true) :
    (mask G R l).card=subsetWeight s := by
  classical
  have filt : mask G R l=R.filter (fun v => s (label v)=true) := by
    ext v; simp only [mask,mem_inter,mem_filter,G.mem_neighborFinset]
    exact ⟨fun ⟨m,r⟩ => ⟨r,(index _ r).mp m⟩,fun ⟨r,m⟩ => ⟨(index _ r).mpr m,r⟩⟩
  rw [filt,card_eq_sum_ones,sum_filter,weighted_sum R label sz (fun i => if s i then 1 else 0)]
  apply sum_congr rfl; intro i _; cases s i <;> simp

/-- Lift the weighted five-class calculation to the actual triangle-free graph.
    The neighbourhood statements hold for every vertex, including those outside R. -/
theorem five_rows_alternative (tri : G.CliqueFree 3) (R : Finset V)
    (label : V → Label) (rep : Label → V)
    (row : ∀ v∈R,G.neighborFinset v=G.neighborFinset (rep (label v)))
    (sz : ∀ i,(R.filter fun v => label v=i).card=weight i)
    (dense : 34≤(G.induce (R : Set V)).edgeFinset.card) :
    ((G.induce (R : Set V)).edgeFinset.card=34 ∧ ∀ v,(G.neighborFinset v∩R).card≠4) ∨
    ∃ d : V → Bool,(∀ v∈R,∀ w∈R,G.Adj v w → d v≠d w) ∧ ∃ k : ℕ,∀ l : V,
      (∃ b : Bool,∀ v∈R,G.Adj l v → d v=b) ∨ (G.neighborFinset l∩R).card=k := by
  classical
  let A (i j : Label) : Bool := decide (G.Adj (rep i) (rep j))
  let S (l : V) (i : Label) : Bool := decide (G.Adj l (rep i))
  have stable (l : V) : Stable A (S l) := by
    intro i j hi hj
    simp only [S,decide_eq_true_eq] at hi hj
    simpa only [A,decide_eq_false_iff_not] using neighbor_independent G tri l (rep i) (rep j)
      ((G.mem_neighborFinset _ _).mpr hi) ((G.mem_neighborFinset _ _).mpr hj)
  have adj (l v : V) (vm : v∈R) : G.Adj l v ↔ S l (label v)=true := by
    simpa only [S,decide_eq_true_eq,G.adj_comm l] using row_congr G (z:=l) (row _ vm)
  have card (l : V) : (mask G R l).card=subsetWeight (S l) := subset_count G R label sz l _ (adj l)
  have factor (v w : V) (vm : v∈R) (wm : w∈R) : G.Adj v w ↔ A (label v) (label w)=true := by
    rw [adj _ _ wm]
    simpa only [S,A,decide_eq_true_eq] using row_congr G (z:=rep (label w)) (row _ vm)
  have sum : (∑ v∈R,(mask G R v).card)=volume A := by
    calc
      _ = ∑ v∈R,subsetWeight (A (label v)) := by
        apply sum_congr rfl; intro v vm
        exact subset_count G R label sz v _ (fun w wm => factor v w vm wm)
      _ = _ := by
        rw [weighted_sum R label sz (fun i => subsetWeight (A i))]
        apply sum_congr rfl; intro i _
        rw [subsetWeight,mul_sum]
        apply sum_congr rfl; intro j _
        cases A i j <;> simp
  have vol := FiveHighParts.induced_volume G R
  change (∑ v∈R,(mask G R v).card)=2*(G.induce (R : Set V)).edgeFinset.card at vol
  have symm (i j) : A i j=A j i := by simp only [A,G.adj_comm (rep i) (rep j)]
  have loop (i) : A i i=false := by simp [A]
  have tf : TriangleFree A := by
    intro i j k ij jk
    simp only [A,decide_eq_true_eq] at ij jk
    simpa only [A,decide_eq_false_iff_not] using neighbor_independent G tri (rep j) (rep i) (rep k)
      ((G.mem_neighborFinset _ _).mpr ij.symm) ((G.mem_neighborFinset _ _).mpr jk)
  rcases five_class_alternative A symm loop tf (by omega) with ⟨n,h⟩|⟨c,ok,k,h⟩
  · exact Or.inl ⟨by omega,fun l eq => h (S l) (stable l) ((card l).symm.trans eq)⟩
  · refine Or.inr ⟨fun v => c (label v),fun v vm w wm vw => ok _ _ ((factor _ _ vm wm).mp vw),k,?_⟩
    intro l
    rcases h (S l) (stable l) with one|one|n
    · exact Or.inl ⟨true,fun v vm lv => one _ ((adj _ _ vm).mp lv)⟩
    · exact Or.inl ⟨false,fun v vm lv => one _ ((adj _ _ vm).mp lv)⟩
    · exact Or.inr ((card l).trans n)

#print axioms five_rows_alternative

/-- Three independent full roots, fifteen attachments to the six low
    vertices, and a remainder consisting of two pairs and three triples give
    a cut losing at most seventeen undirected edges. -/
theorem five_block_cut_85 (tri : G.CliqueFree 3) (mass : G.edgeFinset.card=85)
    (U L : Finset V) (uc : U.card=3) (lc : L.card=6)
    (full : ∀ u∈U,G.degree u=8) (low : ∀ l∈L,G.degree l=7) (iu : ∀ a∈U,∀ b∈U,¬G.Adj a b)
    (hits : (∑ u∈U,(G.neighborFinset u∩L).card)=15)
    (label : V → Label) (rep : Label → V)
    (row : ∀ v∈(L∪U)ᶜ,G.neighborFinset v=G.neighborFinset (rep (label v)))
    (sz : ∀ i,((L∪U)ᶜ.filter fun v => label v=i).card=weight i) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let D := L∪U
  let R := Dᶜ
  let t := (G.induce (L : Set V)).edgeFinset.card
  let e := (G.induce (R : Set V)).edgeFinset.card
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v lv uv => by have := low v lv; have := full v uv; omega
  have lv := FiveHighParts.induced_volume G L
  change (∑ l∈L,(mask G L l).card)=2*t at lv
  have rv := FiveHighParts.induced_volume G R
  change (∑ v∈R,(mask G R v).card)=2*e at rv
  have count := (TwinRest85.residual_account_85 G mass U L lc full low iu).1
  change (∑ v∈R,(mask G R v).card)+16*U.card=86+(∑ l∈L,(mask G L l).card)+2*(∑ u∈U,(mask G L u).card) at count
  change (∑ u∈U,(mask G L u).card)=15 at hits
  have re : e=34+t := by omega
  have ul : (∑ l∈L,(mask G U l).card)=15 := (internal_sum G L U).trans hits
  have deg (l) (lm : l∈L) : (mask G L l).card+(mask G U l).card+(mask G R l).card=7 := by
    rw [←mask_add G l L U lu,←mask_add G l D R disjoint_compl_right]
    simpa [R,mask] using low l lm
  rcases five_rows_alternative G tri R label rep row sz (show 34≤e by omega) with ⟨ee,no4⟩|⟨d,ok,k,alt⟩
  · change e=34 at ee
    have high : ∃ l∈L,3≤(mask G U l).card := by
      by_contra! small
      have h := sum_le_sum (s:=L) (fun l lm => show (mask G U l).card≤2 by have := small l lm; omega)
      rw [ul,sum_const,Nat.nsmul_eq_mul,lc] at h; omega
    obtain ⟨l,lm,three⟩ := high
    have m := card_le_card (show mask G U l⊆U from inter_subset_right)
    have one := single_le_sum (f:=fun z => (mask G L z).card) (fun x _ => Nat.zero_le _) lm
    have := deg l lm
    exact (no4 l (show (mask G R l).card=4 by omega)).elim
  · by_contra bad
    have eq (l) (lm : l∈L) : (mask G R l).card=k := by
      rcases alt l with ⟨b,one⟩|n
      · exact (bad (TwinRest85.monochrome_low_cut_85 G U L uc lc full low iu hits.ge l lm d ok b one)).elim
      · exact n
    have budget := sum_congr rfl deg
    rw [sum_add_distrib,sum_add_distrib,ul,lv,sum_congr (s₁:=L) rfl eq,sum_const,sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,lc] at budget
    omega

#print axioms five_block_cut_85

/-- In the minimum-seven branch with at least fourteen distinct rows, every
    counterexample has one or two degree-eight vertices with a unique row. -/
theorem at_most_two_roots_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,G.neighborFinset v=G.neighborFinset a → v=a
    1≤U.card ∧ U.card≤2 := by
  classical
  intro U
  let L := univ.filter fun v => G.degree v=7
  let R := (L∪U)ᶜ
  let N := fun v => G.neighborFinset v
  obtain ⟨one,most,case3⟩ := TwinRest85.remaining_roots_85 G sat order mass cap floor types bad
  change 1≤U.card at one; change U.card≤3 at most
  refine ⟨one,?_⟩
  by_contra! no
  have three : U.card=3 := by omega
  have root := (case3 three).1
  have hits : (∑ u∈U,(N u∩L).card)=15 := by
    rw [sum_congr rfl (fun u m => show (N u∩L).card=5 from (root u m).1),
      sum_const,Nat.nsmul_eq_mul,three]
  have lc : L.card=6 := six_sevens G order mass cap floor
  have full (u) (m : u∈U) : G.degree u=8 := (mem_filter.mp m).2.1
  have low (l) (m : l∈L) : G.degree l=7 := (mem_filter.mp m).2
  have ind : Independent G U := fun a am b bm => (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor a b
    (full a am) (full b bm) (mem_filter.mp am).2.2 (mem_filter.mp bm).2.2 bad).2
  obtain ⟨five,_,triples⟩ := TwinRest85.three_root_types_85 G sat order mass cap floor types bad three
  have twins : ∀ v∈R,∃ z∈R,z≠v ∧ N z=N v := residual_twins G cap floor
  have sizes (Y) (ym : Y∈R.image N) :
      (R.filter fun v => N v=Y).card=2 ∨ (R.filter fun v => N v=Y).card=3 := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨z,zm,ne,same⟩ := twins v vm
    let F := R.filter fun t => N t=N v
    have up : F.card≤3 := RowBound85.twin_cap_85 G sat.prop order mass cap bad v F (fun _ m => (mem_filter.mp m).2)
    have sub : ({z,v} : Finset V)⊆F := insert_subset (mem_filter.mpr ⟨zm,same⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨vm,rfl⟩))
    have lo := card_le_card sub
    rw [card_pair ne] at lo; change F.card=2 ∨ F.card=3; omega
  obtain ⟨label,rep,_,row,sz⟩ := label_five_rows G R five triples sizes
  exact bad (five_block_cut_85 G sat.prop mass U L three lc full low ind hits label rep row sz)

#print axioms at_most_two_roots_85

open private fiberSum from Deficit85

/-- If all row classes in R are pairs, every vertex has even degree into R. -/
private theorem even_neighbours_of_pairs (R : Finset V)
    (pairs : ∀ Y∈R.image (fun v => G.neighborFinset v),(R.filter fun v => G.neighborFinset v=Y).card=2)
    (x : V) : ∃ k,(mask G R x).card=2*k := by
  classical
  let N := fun v => G.neighborFinset v
  let J := R.image N
  refine ⟨∑ Y∈J,if x∈Y then 1 else 0,?_⟩
  have filt : mask G R x=R.filter (fun v => x∈N v) := by
    ext v; simp [mask,N,and_comm,G.adj_comm x v]
  have count := sum_fiberwise_of_maps_to (s:=R) (t:=J) (g:=N)
    (fun v m => mem_image_of_mem N m) (fun v => if x∈N v then (1:ℕ) else 0)
  rw [filt,card_eq_sum_ones,sum_filter,←count,mul_sum]
  apply sum_congr rfl; intro Y m
  rw [sum_congr rfl (fun v vm => congrArg (fun y : Finset V => if x∈y then (1:ℕ) else 0)
    (show N v=Y from (mem_filter.mp vm).2)),sum_const,Nat.nsmul_eq_mul,show (R.filter fun v => N v=Y).card=2 from pairs Y m]

/-- The remaining possible root counts determine all residual multiplicities:
    one unique full row leaves six pairs and one triple, two leave four pairs
    and two triples. In both cases there are fourteen rows in total and the
    six low rows are distinct. -/
theorem remaining_row_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let N := fun v => G.neighborFinset v
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,N v=N a → v=a
    let R := (L∪U)ᶜ
    (univ.image N).card=14 ∧ (L.image N).card=6 ∧ (R.image N).card+U.card=8 ∧
      ((R.image N).filter fun Y => (R.filter fun v => N v=Y).card=3).card=U.card := by
  classical
  intro N L U R
  let J := R.image N
  let F (Y : Finset V) := R.filter fun v => N v=Y
  let T := J.filter fun Y => (F Y).card=3
  obtain ⟨one,two⟩ := at_most_two_roots_85 G sat order mass cap floor types bad
  change 1≤U.card at one; change U.card≤2 at two
  have lc : L.card=6 := six_sevens G order mass cap floor
  have low (l) (lm : l∈L) : G.degree l=7 := (mem_filter.mp lm).2
  have full (u) (um : u∈U) : G.degree u=8 := (mem_filter.mp um).2.1
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v lm um => by have := low v lm; have := full v um; omega
  have rc : R.card+U.card=16 := by
    change (L∪U)ᶜ.card+U.card=16; rw [card_compl,order,card_union_of_disjoint lu,lc]; omega
  have all : (L∪U)∪R=univ := union_compl _
  have eq : ((L.image N)∪(U.image N))∪J=univ.image N := by
    change _∪R.image N=_; rw [←image_union,←image_union,all]
  have bound := card_union_le ((L.image N)∪(U.image N)) J
  rw [eq] at bound
  have b' := card_union_le (L.image N) (U.image N)
  have lbound := card_image_le (s:=L) (f:=N)
  have ubound := card_image_le (s:=U) (f:=N)
  change 14≤(univ.image N).card at types
  have twins : ∀ v∈R,∃ z∈R,z≠v ∧ N z=N v := residual_twins G cap floor
  have sizes (Y) (ym : Y∈J) : (F Y).card=2 ∨ (F Y).card=3 := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨z,zm,ne,same⟩ := twins v vm
    have up := RowBound85.twin_cap_85 G sat.prop order mass cap bad v (F (N v)) (fun _ m => (mem_filter.mp m).2)
    have sub : ({z,v} : Finset V)⊆F (N v) := insert_subset (mem_filter.mpr ⟨zm,same⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨vm,rfl⟩))
    have lo := card_le_card sub; rw [card_pair ne] at lo; omega
  have sub : T⊆J := filter_subset _ _
  have pair (Y) (ym : Y∈J\T) : (F Y).card=2 := (sizes _ (mem_sdiff.mp ym).1).resolve_right fun h =>
    (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,h⟩)
  have count := sum_sdiff sub (f:=fun Y => (F Y).card)
  rw [sum_congr rfl pair,sum_congr (s₁:=T) rfl (fun _ m => (mem_filter.mp m).2),sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,show (∑ Y∈J,(F Y).card)=R.card from fiberSum G R] at count
  have tj := card_le_card sub
  have impossible (uc : U.card=2) (zero : T.card=0) : False := by
    have pairs (Y) (ym : Y∈J) : (F Y).card=2 := pair _ (mem_sdiff.mpr ⟨ym,fun m => by
      have pos := card_pos.mpr (show T.Nonempty from ⟨Y,m⟩); omega⟩)
    have parity := even_neighbours_of_pairs G R pairs
    have part (v) : (mask G L v).card+(mask G U v).card+(mask G R v).card=G.degree v := by
      rw [←mask_add G v L U lu,←mask_add G v _ R disjoint_compl_right,all]; simp [mask]
    have ind : Independent G U := fun a am b bm => (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor a b
      (full a am) (full b bm) (mem_filter.mp am).2.2 (mem_filter.mp bm).2.2 bad).2
    have classify := (LargeRows85.singleton_frontier_85 G sat order mass cap floor types bad).2.2.2.2
    have every (u) (um : u∈U) : L⊆N u := by
      obtain ⟨_,_,_,options⟩ := classify u um
      have empty : mask G U u=∅ := eq_empty_iff_forall_notMem.mpr fun v m =>
        ind u um v (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
      obtain ⟨k,hk⟩ := parity u
      have h := part u; rw [empty,card_empty,full u um] at h
      have six : (N u∩L).card=6 := by
        rcases options with hh|hh
        · have n : (mask G L u).card=5 := hh.1; omega
        · exact hh.1
      have same : N u∩L=L := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact fun v vm => (mem_inter.mp (same.symm ▸ vm)).1
    obtain ⟨u,um⟩ := card_pos.mp (show 0<U.card by omega)
    obtain ⟨l,lm⟩ := card_pos.mp (show 0<L.card by omega)
    have zeroL : mask G L l=∅ := eq_empty_iff_forall_notMem.mpr fun z zm =>
      neighbor_independent G sat.prop u l z (every u um lm) (every u um (mem_inter.mp zm).2)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)
    have allU : mask G U l=U := inter_eq_right.mpr fun z zm => (G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (every z zm lm)).symm
    obtain ⟨k,hk⟩ := parity l
    have h := part l; rw [zeroL,card_empty,allU,uc,low l lm] at h; omega
  have rows : J.card+U.card=8 := by
    by_contra n
    exact impossible (by omega) (by omega)
  exact ⟨by omega,by omega,rows,show T.card=U.card by omega⟩

#print axioms remaining_row_counts_85

end Erdos23AdjacentNine.FiveBlocks85
