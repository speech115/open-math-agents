import FiveProfileCut16

/-! Edge budgets for the six double neighbourhood classes. All edge counts
are unordered. The argument uses the degree equations and a bipartition
given by one of the four low vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixEdgeCounts16
open SixteenExchange (lows uniques fullRows originals others)
open FiveTotals16 (edgesOn)
open private mask mask_add internal_sum volume_union volume_peel Independent independent_zero
  FiveHighParts.induced_volume from AdjacentNine

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem outside_degree (cap : ∀ x,G.degree x≤8) (x : V) (xl : x∉lows G) : G.degree x=8 := by
  have h := cap x
  by_contra ne
  exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)

private theorem full_budget (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G)
    (D : Finset V) (pairs : ∀ x,(mask G (uniques G)ᶜ x).card=2*(mask G D x).card)
    (x : V) (xu : x∈fullRows G) :
    (mask G (lows G) x).card+(mask G (fullRows G) x).card+2*(mask G D x).card=8 := by
  have h := mask_add G x (uniques G) (uniques G)ᶜ disjoint_compl_right
  have k := mask_add G x (lows G) (fullRows G) disjoint_sdiff
  rw [show lows G∪fullRows G=uniques G from union_sdiff_of_subset sub] at k
  rw [union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],
    G.card_neighborFinset_eq_degree,outside_degree G cap x (mem_sdiff.mp xu).2,k,pairs] at h
  exact h.symm

private theorem edge_balance (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (sub : lows G⊆uniques G) (pc : ((uniques G)ᶜ).card=12) (uc : (fullRows G).card=6)
    (two : ∀ x∈others G,(mask G (lows G) x).card=2) :
    edgesOn G (uniques G)ᶜ+(originals G).card=23+edgesOn G (lows G)+edgesOn G (fullRows G) := by
  classical
  let L := lows G
  let U := fullRows G
  let M := originals G
  let O := others G
  let P := (uniques G)ᶜ
  have mu : M⊆U := filter_subset _ _
  have dis : Disjoint M O := disjoint_sdiff
  have un : M∪O=U := union_sdiff_of_subset mu
  have oc := card_union_of_disjoint dis
  rw [un,uc] at oc
  have ul := sum_union dis (f:=fun x => (mask G L x).card)
  rw [un,sum_congr (s₁:=M) rfl (fun x (xm : x∈M) => (show (mask G L x).card=1 from (mem_filter.mp xm).2)),
    sum_congr (s₁:=O) rfl (fun x (xo : x∈O) => two x xo),sum_const,sum_const] at ul
  simp only [Nat.nsmul_eq_mul,mul_one] at ul
  have lv := FiveHighParts.induced_volume G L
  have uv := FiveHighParts.induced_volume G U
  have pv := FiveHighParts.induced_volume G P
  change (∑ x∈L,(mask G L x).card)=2*edgesOn G L at lv
  change (∑ x∈U,(mask G U x).card)=2*edgesOn G U at uv
  change (∑ x∈P,(mask G P x).card)=2*edgesOn G P at pv
  have inner := volume_union G L U (show Disjoint L U from disjoint_sdiff)
  rw [show L∪U=uniques G from union_sdiff_of_subset sub,lv,uv,ul] at inner
  have total := volume_peel G (uniques G) P disjoint_compl_right
  rw [show uniques G∪P=univ from union_compl _,pv,inner] at total
  simp_rw [show ∀ v,(mask G univ v).card=G.degree v by intro v; simp [mask]] at total
  rw [G.sum_degrees_eq_twice_card_edges,mass,sum_congr (s₁:=P) rfl
    (fun x (xm : x∈P) => outside_degree G cap x (fun xl => mem_compl.mp xm (sub xl))),
    sum_const,Nat.nsmul_eq_mul,pc] at total
  change edgesOn G P+M.card=23+edgesOn G L+edgesOn G U
  omega

/-- An even-degree induced graph with an edge has at least three edges. -/
private theorem at_least_three (U : Finset V) (pos : 0<edgesOn G U)
    (parity : ∀ x∈U,2 ∣ (mask G U x).card) : 3≤edgesOn G U := by
  classical
  let A := U.filter fun x => 0<(mask G U x).card
  have mu : A⊆U := filter_subset _ _
  have vol := FiveHighParts.induced_volume G U
  change (∑ x∈U,(mask G U x).card)=2*edgesOn G U at vol
  have hit : A.Nonempty := by
    by_contra! h
    have zero : ∀ x∈U,(mask G U x).card=0 := by
      intro x xm; by_contra ne
      have m : x∈A := mem_filter.mpr ⟨xm,Nat.pos_of_ne_zero ne⟩
      rw [h] at m; exact notMem_empty _ m
    rw [sum_eq_zero zero] at vol; omega
  obtain ⟨x,xm⟩ := hit
  have deg (z) (zm : z∈A) : 2≤(mask G U z).card := by
    have h := parity z (mu zm); have k := (mem_filter.mp zm).2; omega
  have bound : mask G U x⊆A.erase x := by
    intro y ym
    have xy := (G.mem_neighborFinset x y).mp (mem_inter.mp ym).1
    apply mem_erase.mpr
    exact ⟨xy.ne.symm,mem_filter.mpr ⟨(mem_inter.mp ym).2,card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr xy.symm,mu xm⟩⟩⟩⟩
  have b := card_le_card bound
  rw [card_erase_of_mem xm] at b
  have d := deg x xm
  have lower := sum_le_sum (s:=A) (f:=fun _ => 2) deg
  rw [sum_const,Nat.nsmul_eq_mul] at lower
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun z => (mask G U z).card) mu (by intros; omega)
  omega

private theorem low_bipartition (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(LowPairs16.lowPair G x).card=2)
    (i : V) (il : i∈lows G) :
    let U := fullRows G
    let A := mask G U i
    Independent G A ∧ Independent G (U\A) := by
  classical
  dsimp only
  let U := fullRows G
  let A := mask G U i
  let B := U\A
  have au : A⊆U := inter_subset_right
  have bu : B⊆U := sdiff_subset
  have member (x) (xu : x∈U) : x∈A ↔ i∈LowPairs16.lowPair G x := by
    simp [A,mask,LowPairs16.lowPair,il,xu,G.adj_comm x i]
  have opp (x y) (xu : x∈U) (yu : y∈U) (xy : G.Adj x y) : y∈A ↔ x∉A := by
    rw [member x xu,member y yu,((FiveSectors16.adjacent_iff G sat lc two x y xu yu).mp xy).1]
    simp [il]
  have ia : Independent G A := fun x xm y ym xy => (opp x y (au xm) (au ym) xy).mp ym xm
  have ib : Independent G B := fun x xm y ym xy =>
    (mem_sdiff.mp ym).2 ((opp x y (bu xm) (bu ym) xy).mpr (mem_sdiff.mp xm).2)
  exact ⟨ia,ib⟩

private theorem no_original_edges (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (uc : (fullRows G).card=6)
    (two : ∀ x∈fullRows G,(LowPairs16.lowPair G x).card=2)
    (even : ∀ x∈fullRows G,2 ∣ (mask G (fullRows G) x).card) :
    let s := edgesOn G (fullRows G)
    s=0 ∨ s=4 ∨ s=6 ∨ s=8 := by
  classical
  intro s
  let U := fullRows G
  obtain ⟨i,il⟩ := card_pos.mp (show 0<(lows G).card by omega)
  let A := mask G U i
  let B := U\A
  have au : A⊆U := inter_subset_right
  have dis : Disjoint A B := disjoint_sdiff
  have cover : A∪B=U := union_sdiff_of_subset au
  obtain ⟨ia,ib⟩ := low_bipartition G sat lc two i il
  change Independent G A at ia
  change Independent G B at ib
  have uv : (∑ x∈U,(mask G U x).card)=2*s := FiveHighParts.induced_volume G U
  have cross := volume_union G B A dis.symm
  rw [union_comm B A,cover,independent_zero G B ib,independent_zero G A ia,
    uv] at cross
  have sum := sum_congr (s₁:=A) rfl (fun x (_ : x∈A) => mask_add G x B A dis.symm)
  rw [union_comm B A,cover,sum_add_distrib,independent_zero G A ia] at sum
  have dvd := Finset.dvd_sum (fun x (xm : x∈A) => even x (au xm))
  have tr := ((G.cliqueFree_induce_iff (U : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (U : Set V)=6 from (Fintype.card_coe U).trans uc] at tr
  change s≤9 at tr
  change 2 ∣ ∑ x∈A,(mask G U x).card at dvd
  change 2*s=_ at cross
  by_cases positive : 0<s
  · have lower := at_least_three G U positive even
    change 3≤s at lower
    omega
  · omega

private theorem two_original_edges (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G)
    (D : Finset V) (pairs : ∀ x,(mask G (uniques G)ᶜ x).card=2*(mask G D x).card)
    (mc : (originals G).card=2) (ind : Independent G (others G))
    (thin : ∀ x∈originals G,(mask G (others G) x).card≤1) :
    let s := edgesOn G (fullRows G)
    s=1 ∨ s=2 := by
  classical
  intro s
  let U := fullRows G
  let M := originals G
  let O := others G
  have mu : M⊆U := filter_subset _ _
  have dis : Disjoint M O := disjoint_sdiff
  have un : M∪O=U := union_sdiff_of_subset mu
  have single (x) (xm : x∈M) : (mask G U x).card=1 := by
    have eq := full_budget G cap sub D pairs x (mu xm)
    rw [show (mask G (lows G) x).card=1 from (mem_filter.mp xm).2] at eq
    have part := mask_add G x M O dis
    rw [un] at part
    have incl : mask G M x⊆M.erase x := by
      intro y ym
      exact mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp ym).1).ne.symm,(mem_inter.mp ym).2⟩
    have bound := card_le_card incl
    rw [card_erase_of_mem xm,mc] at bound
    have t := thin x xm
    change (mask G O x).card≤1 at t
    change 1+(mask G U x).card+2*(mask G D x).card=8 at eq
    omega
  have volM := sum_congr (s₁:=M) rfl single
  rw [sum_const,Nat.nsmul_eq_mul,mc] at volM
  have vU : (∑ x∈U,(mask G U x).card)=2*s := FiveHighParts.induced_volume G U
  have vM : (∑ x∈M,(mask G M x).card)=2*edgesOn G M := FiveHighParts.induced_volume G M
  have cross := volume_peel G O M dis.symm
  rw [union_comm O M,un,independent_zero G O ind,vU,vM,volM] at cross
  have bound : edgesOn G M≤1 := by
    have h := (G.induce (M : Set V)).card_edgeFinset_le_card_choose_two
    rw [show Fintype.card (M : Set V)=2 from (Fintype.card_coe M).trans mc] at h
    exact h
  omega

private theorem zero_numbers (e s r k : ℕ) (el : e≤4) (d : r=4*k) (bal : r=23+e+s)
    (cases : s=0 ∨ s=4 ∨ s=6 ∨ s=8) :
    (e=1 ∧ s=0 ∧ r=24) ∨ (e=1 ∧ s=4 ∧ r=28) ∨
    (e=3 ∧ s=6 ∧ r=32) ∨ (e=1 ∧ s=8 ∧ r=32) := by omega

private theorem two_numbers (e s r k : ℕ) (el : e≤4) (d : r=4*k) (bal : r+2=23+e+s)
    (cases : s=1 ∨ s=2) : (e=2 ∧ s=1 ∧ r=24) ∨ (e=1 ∧ s=2 ∧ r=24) := by omega

/-- All possible triples of edge counts in the six-pair branch.
Write e for edges among the four lows, s for edges among the six full
singletons, and r for edges among the twelve repeated vertices. -/
theorem six_edge_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let m := (originals G).card
    let e := edgesOn G (lows G)
    let s := edgesOn G (fullRows G)
    let r := edgesOn G (uniques G)ᶜ
    (m=0 ∧ ((e=1 ∧ s=0 ∧ r=24) ∨ (e=1 ∧ s=4 ∧ r=28) ∨
      (e=3 ∧ s=6 ∧ r=32) ∨ (e=1 ∧ s=8 ∧ r=32))) ∨
    (m=2 ∧ ((e=2 ∧ s=1 ∧ r=24) ∨ (e=1 ∧ s=2 ∧ r=24))) := by
  classical
  intro m e s r
  obtain ⟨jc,pc,uc,classes,counts⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨D,_,scaled,double⟩ := OneTriple85.pair_representatives G _ classes
  obtain ⟨F⟩ := SixteenExchange.exchange_model_85 G sat order mass cap types p dp bad 6 jc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  change (lows G).card=4 at lc
  change lows G⊆uniques G at sub
  have bound := ((G.cliqueFree_induce_iff (lows G : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (lows G : Set V)=4 from (Fintype.card_coe _).trans lc] at bound
  change e≤4 at bound
  change r=4*edgesOn G D at scaled
  have eq := edge_balance G mass cap sub pc uc F.two
  change r+m=23+e+s at eq
  rcases counts with none|two
  · have em := card_eq_zero.mp none
    have cover : others G=fullRows G := by unfold others; rw [em,sdiff_empty]
    have dbl := F.two
    rw [cover] at dbl
    have even (x) (xm : x∈fullRows G) : 2 ∣ (mask G (fullRows G) x).card := by
      have budget := full_budget G cap sub D double x xm
      change (G.neighborFinset x∩lows G).card+_+_=8 at budget
      rw [dbl x xm] at budget; omega
    have choices := no_original_edges G sat lc uc dbl even
    change s=0 ∨ s=4 ∨ s=6 ∨ s=8 at choices
    change m=0 at none
    rw [none,Nat.add_zero] at eq
    exact Or.inl ⟨none,zero_numbers _ _ _ _ bound scaled eq choices⟩
  · have pos : (originals G).Nonempty := card_pos.mp (by omega)
    have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad pos
    have thin := AssignedRows16.at_most_one_double_neighbour_85 G sat order mass cap types p dp bad
    have choices := two_original_edges G cap sub D double two ind thin
    change s=1 ∨ s=2 at choices
    change m=2 at two
    rw [two] at eq
    exact Or.inr ⟨two,two_numbers _ _ _ _ bound scaled eq choices⟩

#print axioms six_edge_profiles_85
end Erdos23AdjacentNine.SixEdgeCounts16
