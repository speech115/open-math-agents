import SixteenExchange

open Finset SimpleGraph
namespace Erdos23AdjacentNine.TripleSixteen
open private neighbor_independent from AdjacentNine
open SixteenExchange

private def seed {n} (T A : Trace n) : Side n := univ.filter fun s => Disjoint s A ∧ weight T A s<6
private def peel {n} (T A : Trace n) (Z : Side n) := Z.filter fun t => 6≤weight T A t+(Z.filter fun s => Disjoint t s).card

private theorem closed {n} (T A : Trace n) (X Y : Side n) (ax : demands T A X Y)
    (ay : demands T A Y X) : X∪Y⊆seed T A ∧ ∀ Z,X∪Y⊆Z → X∪Y⊆peel T A Z := by
  constructor
  · intro t tm
    rcases mem_union.mp tm with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(ax t h).1,(ax t h).2.1⟩
    · exact mem_filter.mpr ⟨mem_univ _,(ay t h).1,(ay t h).2.1⟩
  · intro Z sub t tm
    refine mem_filter.mpr ⟨sub tm,?_⟩
    rcases mem_union.mp tm with h|h
    · exact (ax t h).2.2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _
        (subset_trans (subset_union_right : Y⊆X∪Y) sub))) _)
    · exact (ay t h).2.2.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _
        (subset_trans (subset_union_left : X⊆X∪Y) sub))) _)

set_option maxRecDepth 16384 in
private theorem peel3 : ∀ T A : Trace 3,T.card=3 → peel T A (peel T A (seed T A))=∅ := by decide +kernel

set_option maxRecDepth 16384 in
private theorem six3 : ∀ T A t : Trace 3,T.card=3 → weight T A t=6 → Disjoint t A ∧ A.card≤1 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem last3 : ∀ T A t : Trace 3,T.card=3 → A.card≤1 → ¬A⊆t → weight T A t≤6 := by decide +kernel

private def fives (T A : Trace 4) := (seed T A).filter fun s => 5≤weight T A s

set_option maxRecDepth 16384 in
private theorem peel4 : ∀ T A : Trace 4,T.card=2 → A.Nonempty →
    (fives T A).card≤5 ∧ peel T A (peel T A (peel T A ((seed T A).erase ∅)))=∅ := by decide +kernel

/-- With two double classes and two triple classes, at least one assigned
class forces both active complementary sides to be empty. -/
theorem four_no_active (T A : Trace 4) (tc : T.card=2) (pos : A.Nonempty)
    (X Y : Side 4) (sz : X.card+Y.card≤7) (ax : demands T A X Y) (ay : demands T A Y X) : X=∅ := by
  obtain ⟨cap,end'⟩ := peel4 T A tc pos
  have limit (S U : Side 4) (su : S.card+U.card≤7) (ok : demands T A S U) : S.card≤5 := by
    by_contra! hi
    have narrow : S⊆fives T A := by
      intro t tm
      obtain ⟨sep,wt,need⟩ := ok t tm
      have le := card_le_card (filter_subset (fun u => Disjoint t u) U)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sep,wt⟩,by omega⟩
    have h := card_le_card narrow; omega
  have nonzero (S U : Side 4) (le : U.card≤5) (ok : demands T A S U) : ∅∉S := by
    intro em
    have h := (ok ∅ em).2.2
    simp [weight] at h
    omega
  obtain ⟨initial,step⟩ := closed T A X Y ax ay
  have off : ∅∉X∪Y := fun m => (mem_union.mp m).elim
    (nonzero X Y (limit Y X (by omega) ay) ax) (nonzero Y X (limit X Y sz ax) ay)
  have start : X∪Y⊆(seed T A).erase ∅ := fun t tm => mem_erase.mpr
    ⟨fun eq => off (eq ▸ tm),initial tm⟩
  have z := step _ (step _ (step _ start))
  rw [end'] at z
  exact subset_empty.mp (subset_trans (subset_union_left : X⊆X∪Y) z)

#print axioms four_no_active

private def six (T A : Trace 4) : Side 4 := univ.filter fun t => weight T A t=6
private def through (T A : Trace 4) (j : Fin 4) := (six T A).filter fun t => j∈t

private def assignedTriple (T A : Trace 4) : Prop := T.card=2 → (T∩A).Nonempty →
  (∀ t∈six T A,(t∩A).Nonempty) ∧ (six T A).card+A.card<8
private instance (T A : Trace 4) : Decidable (assignedTriple T A) := by unfold assignedTriple; infer_instance

private def originalCase (T A : Trace 4) (j : Fin 4) (R : Side 4) (q : Trace 4) : Prop :=
  j∉q → (∀ t∈R,Disjoint q t) → (R.Nonempty → Disjoint q A) → R.card+weight T A q=7 →
    A=Tᶜ ∧ R={A} ∧ q=T
private instance (T A : Trace 4) (j : Fin 4) (R : Side 4) (q : Trace 4) : Decidable (originalCase T A j R q) := by
  unfold originalCase; infer_instance
private def bounded {α : Type*} (s : Finset α) (f : α → Prop) := ∀ v∈s,f v
private instance {α : Type*} (s : Finset α) (f : α → Prop) [DecidablePred f] : Decidable (bounded s f) := Finset.decidableDforallFinset
private def allCases (T A : Trace 4) : Prop := T.card=2 → Disjoint T A →
  bounded A fun j => bounded (through T A j).powerset fun R => ∀ q : Trace 4,originalCase T A j R q
private instance (T A : Trace 4) : Decidable (allCases T A) := by unfold allCases; infer_instance

private def labels : List (Trace 4) := [∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}]
private theorem coverLabels : labels.toFinset=univ := by decide +kernel
private def testRow (T : Trace 4) := labels.all fun A => decide (assignedTriple T A ∧ allCases T A)
set_option maxRecDepth 32768
private theorem table4 : labels.all testRow=true := by
  unfold labels
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  repeat' constructor
private theorem counts4 (T A : Trace 4) : assignedTriple T A ∧ allCases T A := by
  have mem (t : Trace 4) : t∈labels := List.mem_toFinset.mp (coverLabels ▸ mem_univ t)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table4 T (mem T)) A (mem A))
set_option maxRecDepth 16384 in
private theorem otherTrace : ∀ T t : Trace 4,T.card=2 → t∈six T Tᶜ → Disjoint t Tᶜ → t=T := by decide +kernel

private theorem sixEmpty : ∀ T t : Trace 4,T.card=2 → weight T ∅ t=6 → t=T := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Three triple neighbourhood classes at sixteen types suffice for a cut
with at most seventeen monochromatic edges. -/
theorem three_triples_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 3 jc
  let O := others G
  let M := originals G
  let U := fullRows G
  have three : D.triples.card=3 := by have h := D.triple_count; omega
  have uc : U.card=9 := by have h := D.unique_count; change U.card+3=12 at h; omega
  have ac : D.assigned.card=M.card := D.assigned_count
  have oc : O.card+D.assigned.card=9 := D.other_count.trans uc
  have full (x) (xu : x∈U) : G.degree x=8 := by
    have h := cap x
    by_contra ne
    exact (mem_sdiff.mp xu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have ou : O⊆U := sdiff_subset
  have mu : M⊆U := filter_subset _ _
  have iso (v) (vo : v∈O) : (G.neighborFinset v∩O).card=0 := by
    by_contra nz
    have pos : 0<(G.neighborFinset v∩O).card := Nat.pos_of_ne_zero nz
    obtain ⟨X,Y,xm,_,ax,ay⟩ := D.active_sides v vo pos
    obtain ⟨initial,step⟩ := closed D.triples D.assigned X Y ax ay
    have end' := step _ (step _ initial)
    rw [peel3 _ _ three] at end'
    exact notMem_empty _ (end' (mem_union_left _ xm))
  have six (v) (vo : v∈O) : weight D.triples D.assigned (D.trace v)=6 := by
    have h := D.degree_eq v (mem_sdiff.mp (ou vo)).2
    rw [D.two v vo,full v (ou vo),iso v vo] at h
    omega
  have atMost : D.assigned.card≤3 := (card_le_univ _).trans_eq (Fintype.card_fin 3)
  obtain ⟨v,vo⟩ := card_pos.mp (show 0<O.card by omega)
  have one := (six3 _ _ _ three (six v vo)).2
  by_cases has : M.Nonempty
  · obtain ⟨x,xm⟩ := has
    have ja : D.original x∈D.assigned := D.assigned_eq ▸ mem_image_of_mem _ xm
    have none : (G.neighborFinset x∩O).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (by
      intro y ym
      obtain ⟨yx,yo⟩ := mem_inter.mp ym
      have xy := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp yx).symm
      have tag := (D.original_sees x xm y (mem_sdiff.mp (ou yo)).2).mpr xy
      exact Finset.disjoint_left.mp (six3 _ _ _ three (six y yo)).1 tag ja))
    have noSelf : D.original x∉D.trace x := fun hit => ((G.mem_neighborFinset _ _).mp
      ((D.original_sees x xm x (mem_sdiff.mp (mu xm)).2).mp hit)).ne rfl
    have bound := last3 _ _ _ three one (fun sub => noSelf (sub ja))
    have h := D.degree_eq x (mem_sdiff.mp (mu xm)).2
    rw [show (G.neighborFinset x∩lows G).card=1 from (mem_filter.mp xm).2,full x (mu xm),none] at h
    omega
  · have em : M=∅ := not_nonempty_iff_eq_empty.mp has
    have whole : O=U := by change U\M=U; rw [em,sdiff_empty]
    have ind : ∀ x∈O,∀ y∈O,¬G.Adj x y := fun x xm y ym adj =>
      notMem_empty y (card_eq_zero.mp (iso x xm) ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,ym⟩)
    have h := independent_identity G O ind
    rw [sum_congr (s₁:=O) rfl (fun x xm => full x (ou xm)),sum_const,Nat.nsmul_eq_mul,whole,uc,mass] at h
    exact bad ⟨fun x => decide (x∈U),by omega⟩

#print axioms three_triples_cut_85

/-- In the two-pair, two-triple branch a single low contact always yields
a cut; any obstruction has only double contacts on its eight full singletons. -/
theorem four_classes_no_original_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (originals G).card=0 := by
  classical
  by_contra nz
  obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 4 jc
  let A := D.assigned
  let T := D.triples
  let O := others G
  let M := originals G
  let Q := D.trace
  have tc : T.card=2 := by have h := D.triple_count; change T.card+4=6 at h; omega
  have ac : A.card=M.card := D.assigned_count
  have assign : A=M.image D.original := D.assigned_eq
  have apos : A.Nonempty := card_pos.mp (by change M.card≠0 at nz; omega)
  have oc : O.card+A.card=8 := by
    have h := D.other_count
    change O.card+A.card=(fullRows G).card at h
    have u := D.unique_count; omega
  have full (x) (xu : x∈fullRows G) : G.degree x=8 := by
    have h := cap x; by_contra ne
    exact (mem_sdiff.mp xu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have ou : O⊆fullRows G := sdiff_subset
  have mu : M⊆fullRows G := filter_subset _ _
  have sixes (v) (vo : v∈O) : Q v∈six T A := by
    have iso : (G.neighborFinset v∩O).card=0 := by
      by_contra non
      have pos : 0<(G.neighborFinset v∩O).card := Nat.pos_of_ne_zero non
      obtain ⟨X,Y,xm,sz,ax,ay⟩ := D.active_sides v vo pos
      change X.card+Y.card≤O.card at sz
      have end' := four_no_active T A tc apos X Y (by have a := card_pos.mpr apos; omega) ax ay
      exact notMem_empty _ (end' ▸ xm)
    have d := D.degree_eq v (mem_sdiff.mp (ou vo)).2
    rw [D.two v vo,iso,full v (ou vo)] at d
    exact mem_filter.mpr ⟨mem_univ _,by change 2+0+weight T A (Q v)=8 at d; omega⟩
  have disTA : Disjoint T A := by
    by_contra off
    have overlap := not_disjoint_iff_nonempty_inter.mp off
    obtain ⟨touch,small⟩ := (counts4 T A).1 tc overlap
    have inj : Set.InjOn Q O := by
      intro x xm y ym eq
      obtain ⟨j,jm⟩ := touch _ (sixes x xm)
      exact D.distinct_hits j (mem_inter.mp jm).2 (mem_filter.mpr ⟨xm,(mem_inter.mp jm).1⟩)
        (mem_filter.mpr ⟨ym,show j∈Q y from eq ▸ (mem_inter.mp jm).1⟩) eq
    have sub : O.image Q⊆six T A := by
      intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm; exact sixes v vm
    have le := card_le_card sub
    rw [card_image_of_injOn inj] at le
    omega
  let hits (j : Fin 4) := O.filter fun v => j∈Q v
  have hitsEq (x) (xm : x∈M) : hits (D.original x)=G.neighborFinset x∩O := by
    ext v
    constructor
    · intro h
      obtain ⟨vo,jq⟩ := mem_filter.mp h
      have xv := (D.original_sees x xm v (mem_sdiff.mp (ou vo)).2).mp jq
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xv).symm,vo⟩
    · intro h
      obtain ⟨vx,vo⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨vo,(D.original_sees x xm v (mem_sdiff.mp (ou vo)).2).mpr
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vx).symm)⟩
  have originalResult (x) (xm : x∈M) : A=Tᶜ ∧ (hits (D.original x)).image Q={A} ∧ Q x=T := by
    let j := D.original x
    let R := (hits j).image Q
    have ja : j∈A := assign ▸ mem_image_of_mem _ xm
    have sub : R⊆through T A j := by
      intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
      exact mem_filter.mpr ⟨sixes v (mem_filter.mp vm).1,(mem_filter.mp vm).2⟩
    have size : R.card=(G.neighborFinset x∩O).card :=
      (card_image_of_injOn (D.distinct_hits j ja)).trans (congrArg Finset.card (hitsEq x xm))
    have nm : j∉Q x := fun h => ((G.mem_neighborFinset _ _).mp
      ((D.original_sees x xm x (mem_sdiff.mp (mu xm)).2).mp h)).ne rfl
    apply (counts4 T A).2 tc disTA j ja R (mem_powerset.mpr sub) (Q x) nm
    · intro t tm; obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
      have vx := (mem_inter.mp (hitsEq x xm ▸ vm)).1
      apply Finset.disjoint_left.mpr
      intro i ix iv
      have xi := (D.representative i).2 x |>.mp ix
      have vi := (D.representative i).2 v |>.mp iv
      exact neighbor_independent G sat.prop (D.rep i) x v
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xi).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vi).symm) ((G.mem_neighborFinset _ _).mp vx)
    · intro non
      exact D.original_excludes x xm (size ▸ card_pos.mpr non)
    · have d := D.degree_eq x (mem_sdiff.mp (mu xm)).2
      rw [show (G.neighborFinset x∩lows G).card=1 from (mem_filter.mp xm).2,full x (mu xm),←size] at d
      change 1+R.card+weight T A (Q x)=8 at d
      omega
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<M.card by change M.card≠0 at nz; omega)
  have eqA := (originalResult x xm).1
  have ca : A.card=2 := by have h := card_compl_add_card T; rw [←eqA,tc,Fintype.card_fin] at h; omega
  have aIn (j) (ja : j∈A) : (hits j).image Q={A} := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp (assign ▸ ja)
    exact (originalResult v vm).2.1
  obtain ⟨j,jt⟩ := card_pos.mp (show 0<T.card by omega)
  let v := D.rep j
  have vl : v∉lows G := by
    obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
      (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
    exact fun h => mem_compl.mp (D.representative j).1 (sub h)
  have reached : A⊆Q v := by
    intro i ia
    obtain ⟨y,ym,rfl⟩ := mem_image.mp (assign ▸ ia)
    have jy : j∈Q y := (originalResult y ym).2.2 ▸ jt
    have vy := ((D.representative j).2 y).mp jy
    exact (D.original_sees y ym v vl).mpr ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vy).symm)
  have heavy : 6≤weight T A (Q v) := by
    have le := card_le_card reached
    rw [weight,inter_eq_right.mpr reached]; omega
  let b := D.original x
  have ba : b∈A := assign ▸ mem_image_of_mem _ xm
  have small : (hits b).card=1 := by
    rw [←card_image_of_injOn (D.distinct_hits b ba),aIn b ba,card_singleton]
  have many : O\hits b⊆G.neighborFinset v∩O := by
    intro y mem
    obtain ⟨yo,no⟩ := mem_sdiff.mp mem
    have sep : Disjoint (Q y) A := by
      apply Finset.disjoint_left.mpr
      intro i iq ia
      have im : Q y∈(hits i).image Q := mem_image_of_mem _ (mem_filter.mpr ⟨yo,iq⟩ : y∈hits i)
      rw [aIn i ia,mem_singleton] at im
      exact no (mem_filter.mpr ⟨yo,im ▸ ba⟩)
    have tr : Q y=T := otherTrace T (Q y) tc (eqA ▸ sixes y yo) (eqA ▸ sep)
    have vy := ((D.representative j).2 y).mp (show j∈Q y from tr ▸ jt)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vy).symm,yo⟩
  have lb := card_le_card many
  rw [card_sdiff_of_subset (filter_subset _ _ : hits b⊆O),small] at lb
  have d := D.degree_eq v vl
  change (G.neighborFinset v∩lows G).card+(G.neighborFinset v∩O).card+weight T A (Q v)=G.degree v at d
  have h := cap v
  omega

#print axioms four_classes_no_original_85

/-- Eight full singletons have two low neighbours each, and at least one pair is adjacent. -/
theorem four_classes_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (others G).card=8 ∧ (∀ x∈others G,(G.neighborFinset x∩lows G).card=2) ∧
    ∃ x∈others G,∃ y∈others G,G.Adj x y := by
  classical
  obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 4 jc
  have orig := four_classes_no_original_85 G sat order mass cap types p dp jc bad
  have ac : D.assigned.card=0 := D.assigned_count.trans orig
  have emptyA : D.assigned=∅ := card_eq_zero.mp ac
  have oc : (others G).card=8 := by have h := D.other_count; have u := D.unique_count; omega
  refine ⟨oc,D.two,?_⟩
  by_contra no
  have tc : D.triples.card=2 := by have h := D.triple_count; omega
  let lowPair (v : V) := G.neighborFinset v∩lows G
  have same (v) (vo : v∈others G) : D.trace v=D.triples := by
    have h0 : G.neighborFinset v∩others G=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro w wm
      obtain ⟨vw,wo⟩ := mem_inter.mp wm
      exact no ⟨v,vo,w,wo,(G.mem_neighborFinset _ _).mp vw⟩)
    have vu : v∈fullRows G := (mem_sdiff.mp vo).1
    have vl := (mem_sdiff.mp vu).2
    have hd : G.degree v=8 := by
      have h := cap v
      by_contra off
      exact vl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have d := D.degree_eq v vl
    rw [D.two v vo,h0,card_empty,emptyA,hd] at d
    exact sixEmpty _ _ tc (by omega)
  have inj : Set.InjOn lowPair (others G) := fun x xm y ym e =>
    D.same_row x xm y ym e ((same x xm).trans (same y ym).symm)
  have sub : (others G).image lowPair⊆(lows G).powersetCard 2 := by
    intro t tm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    exact mem_powersetCard.mpr ⟨inter_subset_right,D.two x xm⟩
  have bound := card_le_card sub
  obtain ⟨lc,_,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  change (lows G).card=4 at lc
  rw [card_image_of_injOn inj,oc,card_powersetCard,lc] at bound
  exact (by decide : ¬8≤Nat.choose 4 2) bound

#print axioms four_classes_frontier_85
end Erdos23AdjacentNine.TripleSixteen
