import FiveSectors16

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveTotals16
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair)
open FiveBlock16 FiveLowModel16 FiveSectors16
open FourSides16 (pairAt opposite)
open private distinctPairs complementaryPairs from FourSides16
open private sees from FiveLowModel16
open private N from Deficit85
open private same_traces from NineteenPairs85
open private mask mask_disjoint volume_union volume_peel FiveHighParts.induced_volume from AdjacentNine

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable abbrev activeVertices := (fullRows G).filter (fun x => 0 < inside G x)
noncomputable abbrev edgesOn (T : Finset V) := (G.induce (T : Set V)).edgeFinset.card

private theorem six_sum (f : Fin 6 → ℕ) : (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [show (univ : Finset (Fin 6))={0,1,2,3,4,5} by decide]; simp; omega

private theorem partition_sides (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(lowPair G x).card=2) :
    ∃ pair : Fin 6 → Finset V,(∀ i,pair i∈(lows G).powersetCard 2) ∧
      (∀ i,pair (opposite i)=lows G\pair i) ∧
      ∀ f : V → ℕ,(∑ x∈activeVertices G,f x)=∑ i : Fin 6,∑ x∈sector G (pair i),f x := by
  classical
  let L := lows G
  let enum := Fintype.equivFinOfCardEq (α:=↥L) (show Fintype.card ↥L=4 by simpa using lc)
  let emb : Fin 4 ↪ V := enum.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let pair (i : Fin 6) := (pairAt i).map emb
  have ps (i) : pair i⊆L := by
    intro v m; obtain ⟨j,_,rfl⟩ := mem_map.mp m; exact (enum.symm j).property
  have pc (i) : (pair i).card=2 := (card_map _).trans (complementaryPairs i).1
  have pi : Function.Injective pair := fun i j eq => distinctPairs i j (map_inj.mp eq)
  have pairs : univ.image pair=L.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro t m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact mem_powersetCard.mpr ⟨ps i,pc i⟩
    · rw [card_powersetCard,show L.card=4 from lc,card_image_of_injective _ pi,card_univ,Fintype.card_fin]; decide
  refine ⟨pair,fun i => mem_powersetCard.mpr ⟨ps i,pc i⟩,?_,?_⟩
  · intro i
    apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset (ps i),lc,pc,pc])
    intro x xm; apply mem_sdiff.mpr; refine ⟨ps _ xm,?_⟩; intro xi
    obtain ⟨j,jm,eq⟩ := mem_map.mp xm
    obtain ⟨k,km,eq'⟩ := mem_map.mp xi
    exact Finset.disjoint_left.mp (complementaryPairs i).2 (emb.injective (eq'.trans eq.symm) ▸ km) jm
  · intro f
    let key (x : V) := Function.invFun pair (lowPair G x)
    have low (x) (xu : x∈fullRows G) : pair (key x)=lowPair G x := by
      have m : lowPair G x∈univ.image pair := pairs ▸ mem_powersetCard.mpr ⟨inter_subset_right,two x xu⟩
      obtain ⟨j,_,eq⟩ := mem_image.mp m
      simp only [key,←eq,Function.leftInverse_invFun pi _]
    have fibre (i : Fin 6) : (activeVertices G).filter (fun x => key x=i)=sector G (pair i) := by
      ext x; simp only [activeVertices,sector,mem_filter]
      constructor
      · rintro ⟨⟨xu,pos⟩,eq⟩; exact ⟨xu,(low x xu).symm.trans (congrArg pair eq),pos⟩
      · rintro ⟨xu,eq,pos⟩; exact ⟨⟨xu,pos⟩,pi ((low x xu).trans eq)⟩
    rw [←sum_fiberwise (activeVertices G) key f]
    exact sum_congr rfl (fun i _ => by rw [fibre])

/-- The possible totals of active vertices and internal edges. -/
def totals (k s : ℕ) : Prop :=
  (k=3 ∧ s=2) ∨ (k=4 ∧ s=3) ∨ (k=6 ∧ (s=4 ∨ s=5 ∨ s=7)) ∨ (k=7 ∧ (s=5 ∨ s=6))

private def withEmpty (k s : ℕ) := (k=0 ∧ s=0) ∨ totals k s
private theorem of_shape (a b e : ℕ) (sh : shape (min a b) (max a b) e) : withEmpty (a+b) e := by
  unfold shape at sh; unfold withEmpty totals; omega
private theorem add_blocks (a b c d : ℕ) (left : withEmpty a b) (right : withEmpty c d) (le : a+c≤7) :
    withEmpty (a+c) (b+d) := by unfold withEmpty totals at *; omega

private theorem active_nonempty (M : Labels G) (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G)
    (two : ∀ x∈fullRows G,(lowPair G x).card=2) (uc : (fullRows G).card=7) (alpha : G.indepNum≤8) :
    (activeVertices G).Nonempty := by
  classical
  by_contra none
  let U := fullRows G
  let F := ((uniques G)ᶜ).filter fun v => M.label v=0
  have fc : F.card=3 := M.count 0
  have zero (x) (xu : x∈U) : inside G x=0 := Nat.eq_zero_of_not_pos
    (fun pos => none ⟨x,mem_filter.mpr ⟨xu,pos⟩⟩)
  have iu (x) (xu : x∈U) (y) (yu : y∈U) (adj : G.Adj x y) : False := by
    have h := card_pos.mpr (show (G.neighborFinset x∩U).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,yu⟩⟩)
    exact (Nat.ne_of_gt h) (zero x xu)
  have apart (x) (xu : x∈U) (y) (yf : y∈F) (adj : G.Adj x y) : False := by
    have t := (sees G M x y (mem_filter.mp yf).1).2 ((G.mem_neighborFinset _ _).mpr adj)
    rw [(mem_filter.mp yf).2] at t
    have d := full_degree G M cap sub two x xu
    rw [zero x xu,weight,if_pos t] at d; omega
  have twin (x) (xf : x∈F) (y) (yf : y∈F) (adj : G.Adj x y) : False := by
    have eq := (M.same_row x (mem_filter.mp xf).1).trans
      (((mem_filter.mp xf).2.trans (mem_filter.mp yf).2.symm) ▸ (M.same_row y (mem_filter.mp yf).1).symm)
    have h := (G.mem_neighborFinset x y).mpr adj
    rw [eq] at h; exact ((G.mem_neighborFinset _ _).mp h).ne rfl
  have ind : G.IsIndepSet ((U∪F : Finset V) : Set V) := by
    intro x xm y ym _
    rcases mem_union.mp xm with xu|xf <;> rcases mem_union.mp ym with yu|yf
    · exact iu x xu y yu
    · exact apart x xu y yf
    · exact fun h => apart y yu x xf h.symm
    · exact twin x xf y yf
  have dis : Disjoint U F := Finset.disjoint_left.mpr fun x xu xf =>
    mem_compl.mp (mem_filter.mp xf).1 (mem_sdiff.mp xu).1
  have h := ind.card_le_indepNum.trans alpha
  change (U∪F).card≤8 at h
  rw [card_union_of_disjoint dis,fc,show U.card=7 from uc] at h; omega

/-- For the five repeated classes, the graph induced by the seven
degree-eight singletons has one of seven possible (active order, size) pairs. -/
theorem seven_singleton_totals_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    totals (activeVertices G).card (edgesOn G (fullRows G)) := by
  classical
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨pair,pm,cmp,dist⟩ := partition_sides G lc two
  let n (i : Fin 6) := (sector G (pair i)).card
  let e (i : Fin 6) := blockEdges G (pair i)
  have shapes (i j : Fin 6) (ij : opposite i=j) : withEmpty (n i+n j) (e i) ∧ e i=e j := by
    have h := low_pair_shapes_85 G sat order mass cap types p dp jc bad (pair i) (pm i)
    dsimp only at h
    rw [←cmp,ij] at h
    exact ⟨of_shape _ _ _ h.1,h.2⟩
  obtain ⟨a,ea⟩ := shapes 0 1 rfl
  obtain ⟨b,eb⟩ := shapes 2 3 rfl
  obtain ⟨c,ec⟩ := shapes 4 5 rfl
  have k : (activeVertices G).card=∑ i,n i := by simpa [n] using dist (fun _ => 1)
  have room : (activeVertices G).card≤7 := uc ▸ card_le_card (filter_subset _ _)
  have total := FiveHighParts.induced_volume G (fullRows G)
  change (∑ x∈fullRows G,inside G x)=2*edgesOn G (fullRows G) at total
  have sum := dist (inside G)
  change _=∑ i,e i at sum
  have trim : (∑ x∈activeVertices G,inside G x)=∑ x∈fullRows G,inside G x := by
    apply sum_subset (filter_subset _ _)
    intro x xu off; exact Nat.eq_zero_of_not_pos (fun pos => off (mem_filter.mpr ⟨xu,pos⟩))
  rw [trim,total,six_sum] at sum
  rw [six_sum] at k
  have ab := add_blocks _ _ _ _ a b (by omega)
  have all := add_blocks _ _ _ _ ab c (by omega)
  rw [show n 0+n 1+(n 2+n 3)+(n 4+n 5)=(activeVertices G).card by omega,
      show e 0+e 2+e 4=edgesOn G (fullRows G) by omega] at all
  obtain ⟨M⟩ := five_labels_85 G sat.prop order mass cap types jc bad
  have non := active_nonempty G M cap sub two uc (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  exact all.resolve_left (fun eq => (Nat.ne_of_gt (card_pos.mpr non)) eq.1)

#print axioms seven_singleton_totals_85
/-- The low pair distinguishes singleton vertices with the same trace.
Every low neighbour of a representative in that trace is unavailable. -/
theorem trace_capacity (M : Labels G) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(lowPair G x).card=2)
    (t : Trace) (j : Label) (jt : j∈t) :
    ((fullRows G).filter fun x => trace G M x=t).card ≤
      Nat.choose (4-(lowPair G (M.rep j)).card) 2 := by
  classical
  let S := (fullRows G).filter fun x => trace G M x=t
  let L := lows G
  let B := lowPair G (M.rep j)
  have sub : S.image (lowPair G)⊆(L\B).powersetCard 2 := by
    intro T tm; obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    obtain ⟨xu,xt⟩ := mem_filter.mp xm
    have jx : M.rep j∈G.neighborFinset x := (seen G M x j).mp (xt ▸ jt)
    have dis := mask_disjoint G sat.prop L ((G.mem_neighborFinset _ _).mp jx)
    apply mem_powersetCard.mpr; refine ⟨?_,two x xu⟩
    intro l lm; exact mem_sdiff.mpr ⟨(mem_inter.mp lm).2,Finset.disjoint_left.mp dis lm⟩
  have inj : Set.InjOn (lowPair G) S := by
    intro x xm y ym eq
    obtain ⟨xu,xt⟩ := mem_filter.mp xm
    obtain ⟨yu,yt⟩ := mem_filter.mp ym
    exact same_traces G sat (uniques G) L lc two (fun v h => (mem_filter.mp h).2)
      xu yu eq (congrArg (Finset.image (N G)) (recover G M (xt.trans yt.symm)))
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,card_sdiff_of_subset (inter_subset_right : B⊆L),show L.card=4 from lc] at h
  exact h

#print axioms trace_capacity

/-- Internal edges in the eleven repeated vertices balance the edges in
the four low vertices and seven full singletons. -/
theorem five_edge_balance_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := lows G
    let U := fullRows G
    let P := (uniques G)ᶜ
    let e := (G.induce (L : Set V)).edgeFinset.card
    let s := (G.induce (U : Set V)).edgeFinset.card
    let r := (G.induce (P : Set V)).edgeFinset.card
    r=17+e+s ∧ e≤4 := by
  classical
  intro L U P e s r
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  change L.card=4 at lc
  change U.card=7 at uc
  have pc : P.card=11 := by
    have b := card_compl_add_card (uniques G)
    have k := card_sdiff_of_subset sub
    change U.card=(uniques G).card-L.card at k
    change P.card+(uniques G).card=Fintype.card V at b
    omega
  change ∀ v∈U,(mask G L v).card=2 at two
  have ul : (∑ v∈U,(mask G L v).card)=14 := by
    rw [sum_congr rfl (fun v vm => two v vm),sum_const,Nat.nsmul_eq_mul,uc]
  have full (x) (xl : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra no
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have lp := FiveHighParts.induced_volume G L
  have up := FiveHighParts.induced_volume G U
  have pp := FiveHighParts.induced_volume G P
  change (∑ v∈L,(mask G L v).card)=2*e at lp
  change (∑ v∈U,(mask G U v).card)=2*s at up
  change (∑ v∈P,(mask G P v).card)=2*r at pp
  have inner := volume_union G L U (show Disjoint L U from disjoint_sdiff)
  rw [show L∪U=uniques G from union_sdiff_of_subset sub,lp,up] at inner
  have total := volume_peel G (uniques G) P disjoint_compl_right
  rw [show uniques G∪P=univ from union_compl _,pp,inner] at total
  simp_rw [show ∀ v,(mask G univ v).card=G.degree v by intro v; simp [mask]] at total
  rw [G.sum_degrees_eq_twice_card_edges,mass,
    sum_congr (s₁:=P) rfl (fun v (vm : v∈P) => full v (fun h => mem_compl.mp vm (sub h))),
    sum_const,Nat.nsmul_eq_mul,pc] at total
  have tr := ((G.cliqueFree_induce_iff (L : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (L : Set V)=4 from (Fintype.card_coe L).trans lc] at tr
  exact ⟨by omega,tr⟩

#print axioms five_edge_balance_85
end Erdos23AdjacentNine.FiveTotals16
