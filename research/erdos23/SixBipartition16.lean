import SixEdgeCounts16

/-! Even degrees across a bipartition constrain the sizes of its parts.
For the six full singleton vertices, every low vertex defines such a
partition by adjacency. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixBipartition16
open SixteenExchange (lows uniques fullRows originals others)
open FiveTotals16 (edgesOn)
open private mask mask_add volume_union Independent independent_zero FiveHighParts.induced_volume from AdjacentNine
open private full_budget low_bipartition from SixEdgeCounts16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem crosses (A B : Finset V) (ind : Independent G A) (x : V) (xm : x∈A) :
    mask G (A∪B) x=mask G B x := by
  ext y
  constructor
  · intro ym
    obtain ⟨xy,side⟩ := mem_inter.mp ym
    exact mem_inter.mpr ⟨xy,(mem_union.mp side).resolve_left (fun ya => ind x xm y ya ((G.mem_neighborFinset _ _).mp xy))⟩
  · exact fun ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,mem_union_right _ (mem_inter.mp ym).2⟩

private theorem cross_count (A B U : Finset V) (dis : Disjoint A B) (cover : A∪B=U)
    (ia : Independent G A) (ib : Independent G B) :
    (∑ x∈B,(mask G A x).card)=edgesOn G U := by
  have vol : (∑ x∈U,(mask G U x).card)=2*edgesOn G U := FiveHighParts.induced_volume G U
  have h := volume_union G A B dis
  rw [cover,independent_zero G A ia,independent_zero G B ib,vol] at h
  omega

/-- When a part has at most two vertices, each non-isolated vertex
opposite it meets the entire part. The edge count is divisible by four. -/
private theorem four_dvd (A B : Finset V) (ac : A.card≤2)
    (evenA : ∀ x∈A,2 ∣ (mask G B x).card) (evenB : ∀ y∈B,2 ∣ (mask G A y).card) :
    4 ∣ ∑ y∈B,(mask G A y).card := by
  classical
  by_cases allzero : ∀ y∈B,(mask G A y).card=0
  · rw [sum_eq_zero allzero]; exact dvd_zero _
  push Not at allzero
  obtain ⟨y,ym,nz⟩ := allzero
  have bnd (v) : (mask G A v).card≤A.card := card_le_card inter_subset_right
  have size : A.card=2 := by have := bnd y; have := evenB y ym; omega
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<A.card by omega)
  have term (v) (vm : v∈B) : (mask G A v).card=2*(if G.Adj x v then 1 else 0) := by
    have ev := evenB v vm
    have bound := bnd v
    by_cases zero : (mask G A v).card=0
    · have ne : ¬G.Adj x v := by
        intro adj
        have m : x∈mask G A v := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,xm⟩
        exact notMem_empty x (card_eq_zero.mp zero ▸ m)
      rw [zero,if_neg ne]
    · have c : (mask G A v).card=2 := by omega
      have same : mask G A v=A := eq_of_subset_of_card_le inter_subset_right (by omega)
      have adj := (G.mem_neighborFinset v x).mp (mem_inter.mp (same.symm ▸ xm : x∈mask G A v)).1
      rw [if_pos adj.symm,c]
  rw [sum_congr rfl term,←mul_sum,sum_boole]
  have same : B.filter (G.Adj x)=mask G B x := by ext v; simp [mask,and_comm]
  rw [same]
  obtain ⟨k,h⟩ := evenA x xm
  refine ⟨k,?_⟩
  change 2*(mask G B x).card=4*k
  rw [h]; omega

private theorem side_total (A B : Finset V) (bound : ℕ) (rows : ∀ x∈A,(mask G B x).card≤bound) :
    (∑ x∈A,(mask G B x).card)≤A.card*bound := by
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum rows

private theorem sizes (A B U : Finset V) (dis : Disjoint A B) (cover : A∪B=U)
    (ia : Independent G A) (ib : Independent G B) (uc : U.card=6)
    (even : ∀ x∈U,2 ∣ (mask G U x).card) :
    (edgesOn G U=6 → A.card=3) ∧ (edgesOn G U=8 → 2 ∣ A.card) := by
  have rev : B∪A=U := (union_comm ..).trans cover
  have parity (P Q : Finset V) (un : P∪Q=U) (ind : Independent G P) (x) (xm : x∈P) :
      2 ∣ (mask G Q x).card := by
    have h := even x (un ▸ mem_union_left Q xm)
    rwa [←un,crosses G P Q ind x xm] at h
  have eA := parity A B cover ia
  have eB := parity B A rev ib
  have n := card_union_of_disjoint dis
  rw [cover,uc] at n
  have hA := cross_count G B A U dis.symm rev ib ia
  have hB := cross_count G A B U dis cover ia ib
  constructor
  · intro six
    by_contra off
    rcases (show A.card≤2 ∨ B.card≤2 by omega) with a|b
    · have h := four_dvd G A B a eA eB; rw [hB,six] at h; omega
    · have h := four_dvd G B A b eB eA; rw [hA,six] at h; omega
  · intro eight
    have grid := side_total G A B B.card (fun _ _ => card_le_card inter_subset_right)
    rw [hA,eight] at grid
    by_contra odd
    have possible : A.card=1 ∨ A.card=3 ∨ A.card=5 := by omega
    rcases possible with a|a|a
    · rw [a,show B.card=5 by omega] at grid; omega
    · have b : B.card=3 := by omega
      have bound := side_total G A B 2 (by
        intro x xm; have h := eA x xm
        have le : (mask G B x).card≤B.card := card_le_card inter_subset_right
        omega)
      rw [hA,eight,a] at bound; omega
    · rw [a,show B.card=1 by omega] at grid; omega

/-- A triangle-free graph with exactly three edges has a vertex of odd
degree. Its even-degree support would have at most three vertices. -/
private theorem odd_at_three (U : Finset V) (tri : G.CliqueFree 3) (three : edgesOn G U=3) :
    ∃ x∈U,¬2 ∣ (mask G U x).card := by
  classical
  by_contra! even
  let A := U.filter fun x => 0<(mask G U x).card
  have au : A⊆U := filter_subset _ _
  have rows (x) (xm : x∈U) : mask G A x=mask G U x := by
    apply Subset.antisymm (fun y ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,au (mem_inter.mp ym).2⟩)
    intro y ym
    obtain ⟨xy,yu⟩ := mem_inter.mp ym
    exact mem_inter.mpr ⟨xy,mem_filter.mpr ⟨yu,card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xy).symm,xm⟩⟩⟩⟩
  have total : (∑ x∈U,(mask G U x).card)=2*edgesOn G U := FiveHighParts.induced_volume G U
  have support : (∑ x∈A,(mask G U x).card)=(∑ x∈U,(mask G U x).card) := by
    apply sum_subset au
    intro x xm off
    by_contra nz
    exact off (mem_filter.mpr ⟨xm,Nat.pos_of_ne_zero nz⟩)
  have size := sum_le_sum (s:=A) (f:=fun _ => 2) (g:=fun x => (mask G U x).card) (by
    intro x xm; have := even x (au xm); have := (mem_filter.mp xm).2; omega)
  rw [sum_const,Nat.nsmul_eq_mul,support,total,three] at size
  have inner : (∑ x∈A,(mask G A x).card)=2*edgesOn G A := FiveHighParts.induced_volume G A
  rw [sum_congr rfl (fun x xm => congrArg card (rows x (au xm))),support,total,three] at inner
  have tr := ((G.cliqueFree_induce_iff (A : Set V) 3).mpr tri.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (A : Set V)=A.card from Fintype.card_coe A] at tr
  change edgesOn G A≤_ at tr
  have cases : A.card=0 ∨ A.card=1 ∨ A.card=2 ∨ A.card=3 := by omega
  rcases cases with c|c|c|c <;> rw [c] at tr <;>
    first | (change edgesOn G A≤0 at tr; omega) | (change edgesOn G A≤1 at tr; omega) | (change edgesOn G A≤2 at tr; omega)

private theorem contact_sizes (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (uc : (fullRows G).card=6)
    (two : ∀ x∈fullRows G,(LowPairs16.lowPair G x).card=2)
    (even : ∀ x∈fullRows G,2 ∣ (mask G (fullRows G) x).card) (i : V) (il : i∈lows G) :
    (edgesOn G (fullRows G)=6 → (mask G (fullRows G) i).card=3) ∧
    (edgesOn G (fullRows G)=8 → 2 ∣ (mask G (fullRows G) i).card) := by
  classical
  let U := fullRows G
  let A := mask G U i
  let B := U\A
  have au : A⊆U := inter_subset_right
  obtain ⟨ia,ib⟩ := low_bipartition G sat lc two i il
  exact sizes G A B U disjoint_sdiff (union_sdiff_of_subset au) ia ib uc even

/-- In the zero-single-contact case, an edge count of six or eight among
the full singletons is incompatible with the parity of the four low degrees. -/
theorem zero_contact_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (none : (originals G).card=0) :
    edgesOn G (lows G)=1 ∧ ((edgesOn G (fullRows G)=0 ∧ edgesOn G (uniques G)ᶜ=24) ∨
      (edgesOn G (fullRows G)=4 ∧ edgesOn G (uniques G)ᶜ=28)) := by
  classical
  let L := lows G
  let U := fullRows G
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨D,_,_,double⟩ := OneTriple85.pair_representatives G _ classes
  change ∀ x,(mask G (uniques G)ᶜ x).card=2*(mask G D x).card at double
  obtain ⟨F⟩ := SixteenExchange.exchange_model_85 G sat order mass cap types p dp bad 6 jc
  have ht : 14≤(univ.image (fun v => G.neighborFinset v)).card := by omega
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆uniques G at sub
  have cover : others G=U := by unfold others; rw [card_eq_zero.mp none,sdiff_empty]
  have two := F.two
  rw [cover] at two
  have parity (x) (xm : x∈U) : 2 ∣ (mask G U x).card := by
    have budget := full_budget G cap sub D double x xm
    change (G.neighborFinset x∩lows G).card+(mask G U x).card+_=8 at budget
    rw [two x xm] at budget; omega
  have sides := contact_sizes G sat lc uc two parity
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have noSix := (TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad).2.1
  have odd (x) (xl : x∈L) : ¬2 ∣ G.degree x := by
    have lt : G.degree x<8 := (mem_filter.mp xl).2
    have lower := floor x
    have ne : G.degree x≠6 := fun h => notMem_empty x
      (card_eq_zero.mp noSix ▸ (mem_filter.mpr ⟨mem_univ x,h⟩ : x∈univ.filter fun v => G.degree v=6))
    omega
  have row (i : V) : G.degree i=(mask G L i).card+(mask G U i).card+2*(mask G D i).card := by
    have h := mask_add G i (uniques G) (uniques G)ᶜ disjoint_compl_right
    have k := mask_add G i L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at k
    rw [union_compl _,show mask G univ i=G.neighborFinset i by simp [mask],G.card_neighborFinset_eq_degree,k,double] at h
    exact h
  have six (e : edgesOn G L=3) (s : edgesOn G U=6) : False := by
    obtain ⟨x,xm,wrong⟩ := odd_at_three G L sat.prop e
    have z := row x
    have part := (sides x xm).1 s
    change (mask G U x).card=3 at part
    have o := odd x xm
    omega
  have eight (e : edgesOn G L=1) (s : edgesOn G U=8) : False := by
    have bound := sum_le_sum (s:=L) (f:=fun _ => 1) (g:=fun x => (mask G L x).card) (by
      intro x xm
      have part := (sides x xm).2 s
      change 2 ∣ (mask G U x).card at part
      have o := odd x xm; have eq := row x; omega)
    have vol : (∑ x∈L,(mask G L x).card)=2*edgesOn G L := FiveHighParts.induced_volume G L
    rw [sum_const,Nat.nsmul_eq_mul,lc,vol,e] at bound
    omega
  obtain ⟨_,cases⟩ := (SixEdgeCounts16.six_edge_profiles_85 G sat order mass cap types p dp bad).resolve_right
    (fun h => (by omega : (originals G).card≠2) h.1)
  rcases cases with ⟨e,s,r⟩|⟨e,s,r⟩|⟨e,s,_⟩|⟨e,s,_⟩
  · exact ⟨e,Or.inl ⟨s,r⟩⟩
  · exact ⟨e,Or.inr ⟨s,r⟩⟩
  · exact (six e s).elim
  · exact (eight e s).elim

#print axioms zero_contact_counts_85

/-- The remaining edge counts, in the order single-contact vertices,
low-low edges, full-singleton edges, and repeated-vertex edges. -/
theorem remaining_edge_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ((originals G).card,edgesOn G (lows G),edgesOn G (fullRows G),edgesOn G (uniques G)ᶜ) ∈
      ({(0,1,0,24),(0,1,4,28),(2,2,1,24),(2,1,2,24)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  rcases SixEdgeCounts16.six_edge_profiles_85 G sat order mass cap types p dp bad with ⟨m,_⟩|⟨m,h|h⟩
  · obtain ⟨e,h|h⟩ := zero_contact_counts_85 G sat order mass cap types p dp bad m
    · exact Or.inl ⟨m,e,h⟩
    · exact Or.inr (Or.inl ⟨m,e,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨m,h⟩))

#print axioms remaining_edge_counts_85

/-- Any one of the three density thresholds gives the desk's colouring. -/
theorem dense_parts_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (dense : 3≤edgesOn G (lows G) ∨ 5≤edgesOn G (fullRows G) ∨ 29≤edgesOn G (uniques G)ᶜ) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  have h := remaining_edge_counts_85 G sat order mass cap types p dp bad
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨_,e,s,r⟩|⟨_,e,s,r⟩|⟨_,e,s,r⟩|⟨_,e,s,r⟩ <;> rw [e,s,r] at dense <;> omega

#print axioms dense_parts_cut_85
end Erdos23AdjacentNine.SixBipartition16
