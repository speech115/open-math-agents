import AssignedSides16

/-! The possible traces of a singleton with one low neighbour are bounded by
the number of distinct compatible traces of its neighbours with two low
neighbours. Conversely, each such neighbour must have a compatible original trace
for every assigned label it meets. -/

open Finset SimpleGraph
namespace Erdos23AdjacentNine.AssignedRows16
open SixteenExchange
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private neighbor_independent mask internal_sum FiveHighParts.induced_volume from AdjacentNine

private def sixes {n} (T A : Trace n) : Side n := univ.filter fun t => weight T A t=6
private def possible {n} (T A : Trace n) (o : ℕ) (j : Fin n) : Side n := univ.filter fun q =>
  let w := weight T A q
  j∉q ∧ w≤7 ∧ 7-w≤o ∧ (0<7-w → Disjoint q A) ∧
    7-w≤((sixes T A).filter (fun t => j∈t ∧ Disjoint q t)).card
private def usable {n} (T A : Trace n) (o : ℕ) : Side n :=
  (sixes T A).filter fun t => allOn (t∩A) fun j =>
    decide (((possible T A o j).filter fun q => Disjoint q t ∧ weight T A q<7).Nonempty)
private def compatible {n} (T A : Trace n) (o : ℕ) : Bool :=
  (allOn A fun j => decide (possible T A o j).Nonempty) &&
  (!allOn (usable T A o) (fun t => decide (t∩A).Nonempty) || decide (o≤(usable T A o).card))

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
private def sets5 : List (Trace 5) := [
  ∅,{0},{1},{2},{3},{4},
  {0,1},{0,2},{0,3},{0,4},{1,2},{1,3},
  {1,4},{2,3},{2,4},{3,4},{0,1,2},{0,1,3},
  {0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},
  {1,3,4},{2,3,4},{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},
  {1,2,3,4},{0,1,2,3,4}]
private theorem cover5 : sets5.toFinset=univ := by decide +kernel
private def sets6 : List (Trace 6) := [
  ∅,{0},{1},{2},{3},{4},
  {5},{0,1},{0,2},{0,3},{0,4},{0,5},
  {1,2},{1,3},{1,4},{1,5},{2,3},{2,4},
  {2,5},{3,4},{3,5},{4,5},{0,1,2},{0,1,3},
  {0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},
  {0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},
  {1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5},
  {0,1,2,3},{0,1,2,4},{0,1,2,5},{0,1,3,4},{0,1,3,5},{0,1,4,5},
  {0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{1,2,3,4},{1,2,3,5},
  {1,2,4,5},{1,3,4,5},{2,3,4,5},{0,1,2,3,4},{0,1,2,3,5},{0,1,2,4,5},
  {0,1,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,4,5}]
private theorem cover6 : sets6.toFinset=univ := by decide +kernel

private def thin {n} (T A : Trace n) (o : ℕ) := allOn A fun j =>
  allOn (possible T A o j) fun q => decide (6≤weight T A q)
private def thinFive (A : Trace 5) := decide (A.card≠1) || decide (∀ j : Fin 5,thin {j} A (7-A.card)=true)
private def thinSix (A : Trace 6) := decide (A.card≠2) || thin ∅ A (6-A.card)
private theorem thinTable5 : sets5.all thinFive=true := by
  unfold sets5
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem thinTable6 : sets6.all thinSix=true := by
  unfold sets6
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private def allowedFive (A : Trace 5) := decide (A.card≤1) || decide (∀ j : Fin 5,
  compatible {j} A (7-A.card)=false)
private def allowedSix (A : Trace 6) := decide (A.card=0 ∨ A.card=2 ∨ A.card=3) ||
  !compatible ∅ A (6-A.card)
private theorem fiveTable : sets5.all allowedFive=true := by
  unfold sets5
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem sixTable : sets6.all allowedSix=true := by
  unfold sets6
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem five_size (T A : Trace 5) (tc : T.card=1) (ok : compatible T A (7-A.card)=true) : A.card≤1 := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp tc
  have h := List.all_eq_true.mp fiveTable A (List.mem_toFinset.mp (cover5 ▸ mem_univ A))
  by_contra non
  have impossible : ∀ k : Fin 5,compatible {k} A (7-A.card)=false := by
    simpa [allowedFive,non] using h
  rw [impossible] at ok; contradiction

private theorem six_size (A : Trace 6) (ok : compatible ∅ A (6-A.card)=true) :
    A.card=0 ∨ A.card=2 ∨ A.card=3 := by
  have h := List.all_eq_true.mp sixTable A (List.mem_toFinset.mp (cover6 ▸ mem_univ A))
  simpa [allowedSix,ok] using h

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem compatible_of_graph {n : ℕ} (D : Model G n) (tri : G.CliqueFree 3)
    (cap : ∀ x,G.degree x≤8) (ind : ∀ x∈others G,∀ y∈others G,¬G.Adj x y) :
    compatible D.triples D.assigned (others G).card=true ∧
      ∀ x∈originals G,D.trace x∈possible D.triples D.assigned (others G).card (D.original x) ∧
        (G.neighborFinset x∩others G).card+weight D.triples D.assigned (D.trace x)=7 := by
  classical
  let O := others G
  let M := originals G
  let A := D.assigned
  let T := D.triples
  let Q := D.trace
  have full (x) (xl : x∉lows G) : G.degree x=8 := by
    have h := cap x; by_contra off
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have ol {v} (vo : v∈O) : v∉lows G := (mem_sdiff.mp (mem_sdiff.mp vo).1).2
  have ml {v} (vm : v∈M) : v∉lows G := (mem_sdiff.mp (mem_filter.mp vm).1).2
  have six (v) (vo : v∈O) : Q v∈sixes T A := by
    have z : G.neighborFinset v∩O=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y ym; obtain ⟨vy,yo⟩ := mem_inter.mp ym; exact ind v vo y yo ((G.mem_neighborFinset _ _).mp vy))
    have d := D.degree_eq v (ol vo)
    rw [D.two v vo,z,card_empty,full v (ol vo)] at d
    exact mem_filter.mpr ⟨mem_univ _,by change 2+0+weight T A (Q v)=8 at d; omega⟩
  have sep {x y} (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr; intro j jx jy
    exact neighbor_independent G tri x y (D.rep j) ((G.mem_neighborFinset _ _).mpr xy)
      (((D.representative j).2 x).mp jx) ((G.mem_neighborFinset _ _).mp (((D.representative j).2 y).mp jy))
  have eqHits (x) (xm : x∈M) : (O.filter fun y => D.original x∈Q y)=G.neighborFinset x∩O := by
    ext y; constructor
    · intro ym; obtain ⟨yo,jy⟩ := mem_filter.mp ym
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
        ((D.original_sees x xm y (ol yo)).mp jy)).symm,yo⟩
    · intro ym; obtain ⟨xy,yo⟩ := mem_inter.mp ym
      exact mem_filter.mpr ⟨yo,(D.original_sees x xm y (ol yo)).mpr ((G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp xy).symm)⟩
  have seven (x) (xm : x∈M) : (G.neighborFinset x∩O).card+weight T A (Q x)=7 := by
    have d := D.degree_eq x (ml xm)
    rw [show (G.neighborFinset x∩lows G).card=1 from (mem_filter.mp xm).2,full x (ml xm)] at d
    change 1+(G.neighborFinset x∩O).card+weight T A (Q x)=8 at d; omega
  have assigned (x) (xm : x∈M) : Q x∈possible T A O.card (D.original x) := by
    have eq := seven x xm
    have inj := D.distinct_hits (D.original x) (D.assigned_eq ▸ mem_image_of_mem _ xm)
    have sub : (G.neighborFinset x∩O).image Q ⊆ (sixes T A).filter (fun t => D.original x∈t ∧ Disjoint (Q x) t) := by
      intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
      exact mem_filter.mpr ⟨six v (mem_inter.mp vm).2,(mem_filter.mp (show v∈O.filter (fun y => D.original x∈Q y) by rwa [eqHits x xm])).2,
        sep ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)⟩
    have count := card_le_card sub
    rw [←eqHits x xm,card_image_of_injOn inj] at count
    change ((O.filter fun y => D.original x∈Q y).card) ≤ _ at count
    rw [eqHits x xm] at count
    have lim := card_le_card (inter_subset_right : G.neighborFinset x∩O⊆O)
    have self : D.original x∉Q x := fun z => ((G.mem_neighborFinset _ _).mp ((D.original_sees x xm x (ml xm)).mp z)).ne rfl
    exact mem_filter.mpr ⟨mem_univ _,self,by omega,by omega,(fun h => D.original_excludes x xm (show 0<(G.neighborFinset x∩O).card by omega)),by omega⟩
  have assign : A=M.image D.original := D.assigned_eq
  have used (v) (vo : v∈O) : Q v∈usable T A O.card := by
    apply mem_filter.mpr; refine ⟨six v vo,allOn_iff.mpr ?_⟩
    intro j mem; obtain ⟨jv,ja⟩ := mem_inter.mp mem
    obtain ⟨x,xm,rfl⟩ := mem_image.mp (assign ▸ ja)
    have hit : v∈G.neighborFinset x∩O := eqHits x xm ▸ mem_filter.mpr ⟨vo,jv⟩
    have deg := seven x xm
    have h := card_pos.mpr (show (G.neighborFinset x∩O).Nonempty from ⟨v,hit⟩)
    exact decide_eq_true ⟨Q x,mem_filter.mpr ⟨assigned x xm,sep ((G.mem_neighborFinset _ _).mp (mem_inter.mp hit).1),by omega⟩⟩
  have okA : allOn A (fun j => decide (possible T A O.card j).Nonempty)=true := by
    apply allOn_iff.mpr; intro j ja
    obtain ⟨x,xm,rfl⟩ := mem_image.mp (assign ▸ ja)
    exact decide_eq_true ⟨_,assigned x xm⟩
  have possibleCount (touch : ∀ t∈usable T A O.card,(t∩A).Nonempty) : O.card≤(usable T A O.card).card := by
    have inj : Set.InjOn Q O := by
      intro x xo y yo eq
      obtain ⟨j,jm⟩ := touch (Q x) (used x xo)
      obtain ⟨jx,ja⟩ := mem_inter.mp jm
      exact D.distinct_hits j ja (mem_filter.mpr ⟨xo,jx⟩) (mem_filter.mpr ⟨yo,show j∈Q y by rwa [←eq]⟩) eq
    have sub : O.image Q⊆usable T A O.card := by
      intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm; exact used v vm
    simpa [card_image_of_injOn inj] using card_le_card sub
  refine ⟨?_,fun x xm => ⟨assigned x xm,seven x xm⟩⟩
  change (allOn A _ && (!allOn (usable T A O.card) _ || decide (O.card≤(usable T A O.card).card)))=true
  rw [okA,Bool.true_and]
  cases h : allOn (usable T A O.card) (fun t => decide (t∩A).Nonempty)
  · rfl
  · have lim := possibleCount (fun t tm => of_decide_eq_true (allOn_iff.mp h t tm))
    simp [lim]

/-- Sum the rows over each of the two singleton sets. Cross edges cancel
modulo two and internal degrees sum to twice the internal edge count. -/
private theorem six_even (D : Model G 6) (cap : ∀ x,G.degree x≤8)
    (ind : ∀ x∈others G,∀ y∈others G,¬G.Adj x y) : 2 ∣ (originals G).card := by
  classical
  let O := others G
  let M := originals G
  let Q := D.trace
  let A := D.assigned
  have t0 : D.triples=∅ := card_eq_zero.mp (by have h := D.triple_count; omega)
  have im : A=M.image D.original := D.assigned_eq
  have imageSize : (M.image D.original).card=M.card := im ▸ D.assigned_count
  have inj : Set.InjOn D.original M := card_image_iff.mp imageSize
  have degree (x) (xl : x∉lows G) : G.degree x=8 := by
    have h := cap x; by_contra off
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have inner (x) (xl : x∉lows G) : (Q x∩A).card=(mask G M x).card := by
    have eq : (G.neighborFinset x∩M).image D.original=Q x∩A := by
      ext j; constructor
      · intro h; obtain ⟨v,vm,rfl⟩ := mem_image.mp h
        obtain ⟨vx,mm⟩ := mem_inter.mp vm
        exact mem_inter.mpr ⟨(D.original_sees v mm x xl).mpr vx,im ▸ mem_image_of_mem _ mm⟩
      · intro h; obtain ⟨jx,ja⟩ := mem_inter.mp h
        obtain ⟨v,vm,rfl⟩ := mem_image.mp (im ▸ ja)
        exact mem_image_of_mem _ (mem_inter.mpr ⟨(D.original_sees v vm x xl).mp jx,vm⟩)
    rw [←eq,card_image_of_injOn (inj.mono (show G.neighborFinset x∩M⊆M from inter_subset_right))]
    rfl
  have row (x) (xl : x∉lows G) :
      (mask G (lows G) x).card+(mask G O x).card+2*(Q x).card+(mask G M x).card=8 := by
    have e := D.degree_eq x xl
    rw [degree x xl,t0] at e
    simp only [weight,inter_empty,card_empty,add_zero] at e
    change (mask G (lows G) x).card+(mask G O x).card+(2*(Q x).card+(Q x∩A).card)=8 at e
    rw [inner x xl] at e; omega
  have mrow (x) (xm : x∈M) : (mask G O x).card+2*(Q x).card+(mask G M x).card=7 := by
    have eq := row x (mem_sdiff.mp (mem_filter.mp xm).1).2
    rw [show (mask G (lows G) x).card=1 from (mem_filter.mp xm).2] at eq; omega
  have orow (x) (xo : x∈O) : 2*(Q x).card+(mask G M x).card=6 := by
    have eq := row x (mem_sdiff.mp (mem_sdiff.mp xo).1).2
    have zero : mask G O x=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y ym; obtain ⟨xy,yo⟩ := mem_inter.mp ym
      exact ind x xo y yo ((G.mem_neighborFinset _ _).mp xy))
    rw [show (mask G (lows G) x).card=2 from D.two x xo,zero,card_empty] at eq; omega
  have sumM := sum_congr (s₁:=M) rfl mrow
  have sumO := sum_congr (s₁:=O) rfl orow
  simp only [sum_add_distrib,←mul_sum,sum_const,Nat.nsmul_eq_mul] at sumM sumO
  have vol : (∑ x∈M,(mask G M x).card)=2*(G.induce (M : Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G M
  rw [internal_sum G M O,vol] at sumM
  change 2 ∣ M.card
  omega

/-- Counts of degree-eight singleton vertices with a single low neighbour in
the two remaining profiles of a hypothetical sixteen-type obstruction. -/
theorem remaining_original_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let j := (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card
    (j=5 ∧ (originals G).card≤1) ∨ (j=6 ∧ ((originals G).card=0 ∨ (originals G).card=2)) := by
  classical
  intro j
  rcases FourFinish16.remaining_sixteen_profiles_85 G sat order mass cap types p dp bad with h|h
  · left; refine ⟨h.1,?_⟩
    by_cases z : (originals G).card=0
    · omega
    obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 5 h.1
    have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad
      (card_pos.mp (Nat.pos_of_ne_zero z))
    have ok := (compatible_of_graph G D sat.prop cap ind).1
    have tc : D.triples.card=1 := by have h := D.triple_count; omega
    have oc : (others G).card=7-D.assigned.card := by have h := D.other_count; have u := D.unique_count; omega
    rw [oc] at ok
    exact D.assigned_count ▸ five_size D.triples D.assigned tc ok
  · right; refine ⟨h.1,?_⟩
    by_cases z : (originals G).card=0
    · exact Or.inl z
    obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 6 h.1
    have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad
      (card_pos.mp (Nat.pos_of_ne_zero z))
    have ok := (compatible_of_graph G D sat.prop cap ind).1
    have tc : D.triples=∅ := card_eq_zero.mp (by have h := D.triple_count; omega)
    have oc : (others G).card=6-D.assigned.card := by have h := D.other_count; have u := D.unique_count; omega
    rw [oc,tc] at ok
    have choices := six_size D.assigned ok
    rw [D.assigned_count] at choices
    have even := six_even G D cap ind
    omega

#print axioms remaining_original_counts_85

/-- Every single-contact full singleton sees at most one double-contact
full singleton in any remaining sixteen-type obstruction. -/
theorem at_most_one_double_neighbour_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∀ x∈originals G,(G.neighborFinset x∩others G).card≤1 := by
  classical
  intro x xm
  have pos := card_pos.mpr (show (originals G).Nonempty from ⟨x,xm⟩)
  have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad ⟨x,xm⟩
  have small {n} (D : Model G n) (th : thin D.triples D.assigned (others G).card=true) :
      (G.neighborFinset x∩others G).card≤1 := by
    obtain ⟨qm,deg⟩ := (compatible_of_graph G D sat.prop cap ind).2 x xm
    have ja : D.original x∈D.assigned := D.assigned_eq ▸ mem_image_of_mem _ xm
    have lim : 6≤weight D.triples D.assigned (D.trace x) :=
      of_decide_eq_true (allOn_iff.mp (allOn_iff.mp th _ ja) _ qm)
    omega
  rcases remaining_original_counts_85 G sat order mass cap types p dp bad with h|h
  · obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 5 h.1
    have size : D.assigned.card=1 := by rw [D.assigned_count]; omega
    have tc : D.triples.card=1 := by have z := D.triple_count; omega
    obtain ⟨j,je⟩ := card_eq_one.mp tc
    have all := List.all_eq_true.mp thinTable5 D.assigned (List.mem_toFinset.mp (cover5 ▸ mem_univ _))
    have th : ∀ j : Fin 5,thin {j} D.assigned (7-D.assigned.card)=true := by
      simpa [thinFive,size] using all
    apply small D
    rw [je,show (others G).card=7-D.assigned.card by have a := D.other_count; have b := D.unique_count; omega]
    exact th j
  · obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 6 h.1
    have size : D.assigned.card=2 := by rw [D.assigned_count]; omega
    have tc : D.triples=∅ := card_eq_zero.mp (by have z := D.triple_count; omega)
    have all := List.all_eq_true.mp thinTable6 D.assigned (List.mem_toFinset.mp (cover6 ▸ mem_univ _))
    apply small D
    rw [tc,show (others G).card=6-D.assigned.card by have a := D.other_count; have b := D.unique_count; omega]
    simpa only [thinSix,if_neg,Bool.false_or,size,ne_eq,not_true_eq_false,decide_false] using all

#print axioms at_most_one_double_neighbour_85
end Erdos23AdjacentNine.AssignedRows16
