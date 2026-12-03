import SixCycleCut16

/-! Recover the six full singleton rows from the induced graph on the four
low vertices and one representative of each doubled neighbourhood. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixSkeleton16
open SixteenExchange (lows uniques fullRows)
open FiveTotals16 (edgesOn)
open SixCycleQuot16 (Representatives)
open private mask mask_add internal_sum neighbor_independent from AdjacentNine
open private common_of_nonedge from ThreeSevens85
open private outside_degree from SixEdgeCounts16
open private translate from SixCycleCut16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Candidate neighbourhoods of full singletons, within the ten-vertex graph. -/
noncomputable def candidates (L D : Finset V) : Finset (Finset V) :=
  (L∪D).powerset.filter fun s =>
    (s∩L).card=2 ∧ (s∩D).card=3 ∧ (∀ x∈s,∀ y∈s,¬G.Adj x y) ∧
      ∀ y∈(L∪D)\s,∃ z∈s,G.Adj y z

private theorem project (R : Representatives G (uniques G)ᶜ) (x : V) (notFull : x∉fullRows G) :
    ∃ z∈lows G∪R.vertices,∀ y,G.Adj y x ↔ G.Adj y z := by
  classical
  by_cases xl : x∈lows G
  · exact ⟨x,mem_union_left _ xl,fun _ => Iff.rfl⟩
  have xp : x∈(uniques G)ᶜ := mem_compl.mpr (fun u => notFull (mem_sdiff.mpr ⟨u,xl⟩))
  obtain ⟨d,dm,h⟩ := translate G _ R x xp
  exact ⟨d,mem_union_right _ dm,fun y => (G.mem_neighborFinset y x).symm.trans ((h y).trans (G.mem_neighborFinset y d))⟩

/-- Six singleton rows give distinct maximal independent subsets of the
ten-vertex graph, with column counts inherited from the original graph. -/
theorem realize_rows (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (R : Representatives G (uniques G)ᶜ) (uc : (fullRows G).card=6)
    (rows : ∀ x∈fullRows G,(mask G (lows G) x).card=2 ∧ (mask G (fullRows G) x).card=0 ∧
        (mask G (uniques G)ᶜ x).card=6) :
    ∃ A⊆candidates G (lows G) R.vertices,A.card=6 ∧ (∀ s∈A,∀ t∈A,¬Disjoint s t) ∧
      ∀ j,(A.filter fun s => j∈s).card=
        (if j∈lows G∪R.vertices then (mask G (fullRows G) j).card else 0) := by
  classical
  let U := fullRows G
  let L := lows G
  let D := R.vertices
  let M := L∪D
  let t := mask G M
  have off (j : V) (jm : j∈M) : j∉U := by
    intro ju
    obtain ⟨jb,jl⟩ := mem_sdiff.mp ju
    rcases mem_union.mp jm with h|h
    · exact jl h
    · exact mem_compl.mp (R.subset h) jb
  have indep (x y : V) (xu : x∈U) (yu : y∈U) : ¬G.Adj x y := by
    intro xy
    have m : y∈mask G U x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yu⟩
    exact notMem_empty y ((card_eq_zero.mp (rows x xu).2.1) ▸ m)
  have valid (x : V) (xu : x∈U) : t x∈candidates G L D := by
    have xl : t x∩L=mask G L x := by simp only [t,M,mask,inter_assoc,inter_eq_right.mpr (show L⊆L∪D from subset_union_left)]
    have xd : t x∩D=mask G D x := by simp only [t,M,mask,inter_assoc,inter_eq_right.mpr (show D⊆L∪D from subset_union_right)]
    have size := (rows x xu).2.2
    have twice : (mask G (uniques G)ᶜ x).card=2*(mask G D x).card := R.neighbours x
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr inter_subset_right,?_,?_,?_,?_⟩
    · rw [xl]; exact (rows x xu).1
    · rw [xd]; omega
    · intro i im j jm; exact neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    · intro y ym
      obtain ⟨ym,non⟩ := mem_sdiff.mp ym
      have xy : ¬G.Adj x y := fun h => non (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,ym⟩)
      obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat (p:=x) (q:=y) (fun e => off y ym (e ▸ xu)) xy
      obtain ⟨d,dm,same⟩ := project G R w (fun wu => indep x w xu wu xw)
      exact ⟨d,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((same x).mp xw),dm⟩,(same y).mp yw⟩
  have inj : Set.InjOn t (↑U) := by
    intro x xu y yu eq
    apply (mem_filter.mp (mem_sdiff.mp yu).1).2 x
    ext w
    simp only [mem_neighborFinset]
    by_cases wu : w∈U
    · exact iff_of_false (indep x w xu wu) (indep y w yu wu)
    · obtain ⟨d,dm,same⟩ := project G R w wu
      change d∈M at dm
      have equiv : d∈t x ↔ d∈t y := eq ▸ Iff.rfl
      simp only [t,mask,mem_inter,dm,and_true,mem_neighborFinset] at equiv
      exact (same x).trans (equiv.trans (same y).symm)
  let A := U.image t
  refine ⟨A,?_,(card_image_of_injOn inj).trans uc,?_,?_⟩
  · intro s sm; obtain ⟨x,xu,rfl⟩ := mem_image.mp sm; exact valid x xu
  · intro s sm v vm dis
    obtain ⟨x,xu,rfl⟩ := mem_image.mp sm
    obtain ⟨y,yu,rfl⟩ := mem_image.mp vm
    by_cases e : x=y
    · subst y
      have q : (t x∩L).card=2 := (mem_filter.mp (valid x xu)).2.1
      obtain ⟨i,im⟩ := card_pos.mp (show 0<(t x∩L).card by omega)
      exact Finset.disjoint_left.mp dis (mem_inter.mp im).1 (mem_inter.mp im).1
    · obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat e (indep x y xu yu)
      obtain ⟨d,dm,h⟩ := project G R w (fun wu => indep x w xu wu xw)
      exact Finset.disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((h x).mp xw),dm⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((h y).mp yw),dm⟩)
  · intro j; by_cases jm : j∈M
    · rw [if_pos jm]
      have eq : A.filter (fun s => j∈s)=(mask G U j).image t := by
        ext s
        constructor
        · intro h
          obtain ⟨sA,js⟩ := mem_filter.mp h
          obtain ⟨x,xu,rfl⟩ := mem_image.mp sA
          exact mem_image.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp js).1).symm,xu⟩,rfl⟩
        · intro h; obtain ⟨x,xm,rfl⟩ := mem_image.mp h
          obtain ⟨jx,xu⟩ := mem_inter.mp xm
          exact mem_filter.mpr ⟨mem_image_of_mem _ xu,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jx).symm,jm⟩⟩
      exact (congrArg card eq).trans (card_image_of_injOn (fun x xm y ym => inj (mem_inter.mp xm).2 (mem_inter.mp ym).2))
    · rw [if_neg jm]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s sm
      obtain ⟨sa,js⟩ := mem_filter.mp sm
      obtain ⟨x,_,rfl⟩ := mem_image.mp sa
      exact jm (mem_inter.mp js).2

#print axioms realize_rows

/-- The ten-vertex graph has one low-low edge, six low-representative
edges and six representative-representative edges. The six realized rows
can be chosen from its candidate list with the exact representative degrees. -/
theorem skeleton_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := lows G
    ∃ D : Finset V,Disjoint L D ∧ L.card=4 ∧ D.card=6 ∧ edgesOn G L=1 ∧ edgesOn G D=6 ∧
      (∑ x∈L,(mask G D x).card)=6 ∧ (∀ x∈L,(mask G D x).card≤3) ∧
      ∃ A⊆candidates G L D,A.card=6 ∧ (∀ s∈A,∀ t∈A,¬Disjoint s t) ∧ ∀ j∈D,
        (A.filter fun s => j∈s).card+(mask G L j).card+2*(mask G D j).card=8 := by
  classical
  intro L
  let P := (uniques G)ᶜ
  let U := fullRows G
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨R⟩ := SixCycleQuot16.choose_representatives G P jc classes
  let D := R.vertices
  obtain ⟨_,paired,one,rows⟩ := SixCycleCut16.only_edgeless_singletons_85 G sat order mass cap types p dp bad
  obtain ⟨lc,sub,_,total⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  obtain ⟨empty,_,_,_⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  change 2*edgesOn G L+2*U.card+(∑ x∈P,(mask G L x).card)=26+(SixteenExchange.originals G).card at total
  rw [empty,card_empty,show edgesOn G L=1 from one,show U.card=6 from uc,internal_sum] at total
  have scale := sum_congr (s₁:=L) rfl (fun x (_ : x∈L) => R.neighbours x)
  change (∑ x∈L,(mask G P x).card)=∑ x∈L,2*(mask G D x).card at scale
  rw [←mul_sum] at scale
  have cross : (∑ x∈L,(mask G D x).card)=6 := by omega
  have es : edgesOn G P=4*edgesOn G D := R.edges
  have ep : edgesOn G P=24 := paired
  have sep : Disjoint L D := Finset.disjoint_left.mpr (fun {_} xl xd => mem_compl.mp (R.subset xd) (sub xl))
  have degree (x : V) : (mask G L x).card+(mask G U x).card+2*(mask G D x).card=G.degree x := by
    have h := mask_add G x (uniques G) P disjoint_compl_right
    have k := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at k
    rw [show uniques G∪P=univ from union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],
      G.card_neighborFinset_eq_degree,k] at h
    exact (congrArg (_ + ·) (show (mask G P x).card=2*(mask G D x).card from R.neighbours x)).symm.trans h.symm
  obtain ⟨A,am,ac,meet,hit⟩ := realize_rows G sat R uc rows
  refine ⟨D,sep,lc,R.count,one,by omega,cross,?_,A,am,ac,meet,?_⟩
  · intro x xl; have h := degree x; have lt : G.degree x<8 := (mem_filter.mp xl).2; omega
  · intro j jd
    have h := hit j
    rw [if_pos (mem_union_right L jd)] at h
    have g := degree j
    have high := outside_degree G cap j (fun jl => Finset.disjoint_left.mp sep jl jd)
    change (A.filter fun s => j∈s).card=(mask G U j).card at h
    omega

#print axioms skeleton_85
end Erdos23AdjacentNine.SixSkeleton16
