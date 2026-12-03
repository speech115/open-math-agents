import SixRowCounts16

/-! Keep the low-column parity as well as the representative degrees while
classifying the actual graph and its six different singleton rows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixActualShapes16
open SixteenExchange (lows uniques fullRows)
open FiveTotals16 (edgesOn)
open SixCoreShapes16 (Label neighbours feasible)
open SixRowCounts16 (mult)
open SixSkeleton16 (candidates)
open SixCycleQuot16 (Representatives)
open private mask mask_add from AdjacentNine
open private outside_degree from SixEdgeCounts16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Layout where
  reps : Representatives G (uniques G)ᶜ
  label : Label ↪ V
  shape : Fin 7
  family : Finset (Finset V)
  cover : univ.map label=reps.vertices
  edges : ∀ i j,G.Adj (label i) (label j) ↔ j∈neighbours shape i
  separate : Disjoint (lows G) reps.vertices
  lowCount : (lows G).card=4
  lowEdge : edgesOn G (lows G)=1
  members : family⊆candidates G (lows G) reps.vertices
  six : family.card=6
  intersect : ∀ s∈family,∀ t∈family,¬Disjoint s t
  degree : ∀ j∈reps.vertices,(family.filter fun s => j∈s).card+
      (G.neighborFinset j∩lows G).card+2*(G.neighborFinset j∩reps.vertices).card=8
  lowParity : ∀ x∈lows G,((G.neighborFinset x∩lows G).card+(family.filter fun s => x∈s).card)%2=1
  multiplicities :
    let m := mult shape label reps.vertices family
    (shape=1 ∧ m 0=1 ∧ m 1=2 ∧ m 2=1 ∧ m 3=2 ∧ m 4=0) ∨
    (shape=4 ∧ m 0=1 ∧ m 1=1 ∧ m 2=2 ∧ m 3=2 ∧ m 4=0)

/-- Any counterexample at these parameters has one of the two remaining
labelled core graphs, with the specified row multiplicities and low parity. -/
theorem two_actual_shapes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : Nonempty (Layout G) := by
  classical
  let L := lows G
  let U := fullRows G
  let P := (uniques G)ᶜ
  have ht : 14≤(univ.image (fun v => G.neighborFinset v)).card := by omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨R⟩ := SixCycleQuot16.choose_representatives G P jc classes
  obtain ⟨_,paired,one,rows⟩ := SixCycleCut16.only_edgeless_singletons_85 G sat order mass cap types p dp bad
  obtain ⟨A,am,ac,meet,hit⟩ := SixSkeleton16.realize_rows G sat R uc rows
  let D := R.vertices
  have ep : edgesOn G P=24 := paired
  have es : edgesOn G P=4*edgesOn G D := R.edges
  obtain ⟨k,f,cover,edge⟩ := SixCoreOrbit16.classify G D R.count (by omega) sat.prop
  have sep : Disjoint L D := Finset.disjoint_left.mpr (fun {_} xl xd => mem_compl.mp (R.subset xd) (sub xl))
  have deg (x) : (mask G L x).card+(mask G U x).card+2*(mask G D x).card=G.degree x := by
    have h := mask_add G x (uniques G) P disjoint_compl_right
    have q := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at q
    rw [show uniques G∪P=univ from union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],
      G.card_neighborFinset_eq_degree,q] at h
    exact (congrArg (_ + ·) (show (mask G P x).card=2*(mask G D x).card from R.neighbours x)).symm.trans h.symm
  have count (x) (m : x∈L∪D) : (A.filter fun s => x∈s).card=(mask G U x).card := by
    change x∈lows G∪R.vertices at m
    simpa only [if_pos m] using hit x
  have balance (j) (jd : j∈D) : (A.filter fun s => j∈s).card+(mask G L j).card+2*(mask G D j).card=8 := by
    rw [count j (mem_union_right L jd),add_comm (mask G U j).card,deg]
    exact outside_degree G cap j (fun jl => Finset.disjoint_left.mp sep jl jd)
  obtain ⟨bound,ok⟩ := SixRowCounts16.feasible_rows G L D lc one sat.prop A am ac balance k f cover edge
  refine ⟨⟨R,f,k,A,cover,edge,sep,lc,one,am,ac,meet,balance,?_,SixCoreShapes16.two_patterns k _ bound ok⟩⟩
  intro x xl
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 x
  have no6 := (TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad).2.1
  have ne : G.degree x≠6 := fun h => notMem_empty x
    (card_eq_zero.mp no6 ▸ (mem_filter.mpr ⟨mem_univ x,h⟩ : x∈univ.filter fun v => G.degree v=6))
  have lt : G.degree x<8 := (mem_filter.mp xl).2
  change ((mask G L x).card+(A.filter fun s => x∈s).card)%2=1
  rw [count x (mem_union_left _ xl)]
  have d := deg x
  omega

#print axioms two_actual_shapes_85

private theorem bounds : ∀ k : Fin 7,k=1 ∨ k=4 → ∀ i : Label,
    1≤(neighbours k i).card ∧ (neighbours k i).card≤3 := by decide +kernel

/-- A repeated vertex with no repeated neighbours or at least eight of
them guarantees the required colouring. -/
theorem extreme_pair_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (x : V) (xp : x∉uniques G)
    (extreme : (G.neighborFinset x∩(uniques G)ᶜ).card=0 ∨ 8≤(G.neighborFinset x∩(uniques G)ᶜ).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨M⟩ := two_actual_shapes_85 G sat order mass cap types p dp bad
  obtain ⟨v,vm,eq⟩ := M.reps.covers x (mem_compl.mpr xp)
  obtain ⟨i,_,rfl⟩ := mem_map.mp (M.cover.symm ▸ vm)
  have same : (neighbours M.shape i).map M.label=G.neighborFinset x∩M.reps.vertices := by
    rw [←eq,←M.cover]
    ext z; constructor
    · intro zm; obtain ⟨j,jm,rfl⟩ := mem_map.mp zm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((M.edges i j).mpr jm),mem_map_of_mem _ (mem_univ _)⟩
    · intro zm; obtain ⟨iz,zD⟩ := mem_inter.mp zm; obtain ⟨j,_,rfl⟩ := mem_map.mp zD
      exact mem_map.mpr ⟨j,(M.edges i j).mp ((G.mem_neighborFinset _ _).mp iz),rfl⟩
  have count := congrArg card same
  rw [card_map] at count
  have h := bounds M.shape (M.multiplicities.imp And.left And.left) i
  have double := M.reps.neighbours x
  omega

#print axioms extreme_pair_cut_85
end Erdos23AdjacentNine.SixActualShapes16
