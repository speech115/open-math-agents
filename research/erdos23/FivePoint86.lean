import FourPointCut86

/-! A five-point intersection forces the four high vertices into two neighbourhood classes. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FivePoint86
open private Independent mask mask_add mask_disjoint neighbor_independent volume_peel volume_union
  independent_zero FiveHighParts.induced_volume from AdjacentNine
open private FourLow86.root_budget from FourLow86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem outside_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    (∀ z∈Sᶜ,2≤(mask G S z).card) ∧ (Sᶜ.filter fun z => (mask G S z).card=2).card≤1 := by
  classical
  intro S
  constructor
  · intro z oz
    have h := (FourLow86.root_budget G sat order mass cap four bad a da).2 {z}
      (singleton_subset_iff.mpr oz) (fun i hi j hj => by
        rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _)
    simp only [sum_singleton] at h
    have floor := single_le_sum (f:=fun v => 8-G.degree v) (fun _ _ => Nat.zero_le _) oz
    change G.degree z+(∑ v∈Sᶜ,(8-G.degree v))≤4+2*(mask G S z).card at h
    omega
  · apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact bad (FourLow86.two_low_cut G sat order mass cap four a da x (mem_compl.mp (mem_filter.mp hx).1)
      (mem_filter.mp hx).2 y (mem_compl.mp (mem_filter.mp hy).1) (Ne.symm ne) (mem_filter.mp hy).2)

/-- Seeing two vertices on one exclusive side leaves at most one neighbour on the
other. Any such neighbour is the unique two-attachment vertex at the first root. -/
private theorem exclusive_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) (z : V) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    2≤(mask G (R \ S) z).card → (mask G (S \ R) z).card≤1 := by
  classical
  intro S R h
  let P := S \ R
  let Q := R \ S
  let L := Rᶜ.filter fun x => (mask G R x).card=2
  obtain ⟨lo,unique⟩ := outside_counts G sat order mass cap four bad b db
  have split := card_sdiff_add_card_inter R S
  rw [inter_comm R S,show (S∩R).card=5 from five,show R.card=9 from (G.card_neighborFinset_eq_degree b).trans db] at split
  have q4 : Q.card=4 := by change Q.card+5=9 at split; omega
  have sub : mask G P z⊆L := by
    intro x hx
    have xp := (mem_inter.mp hx).2
    have xout : x∈Rᶜ := mem_compl.mpr (mem_sdiff.mp xp).2
    refine mem_filter.mpr ⟨xout,?_⟩
    have inQ : mask G R x⊆Q := by
      intro i hi
      refine mem_sdiff.mpr ⟨(mem_inter.mp hi).2,?_⟩
      intro si
      exact neighbor_independent G sat.prop a x i (mem_sdiff.mp xp).1 si
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
    have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    have dis := (mask_disjoint G sat.prop R zx.symm).mono_right
      (show mask G Q z⊆mask G R z from fun _ hi => mem_inter.mpr
        ⟨(mem_inter.mp hi).1,(mem_sdiff.mp (mem_inter.mp hi).2).1⟩)
    have count := card_le_card (show mask G R x ∪ mask G Q z⊆Q from union_subset inQ inter_subset_right)
    rw [card_union_of_disjoint dis,q4] at count
    change 2≤(mask G Q z).card at h
    have lower : 2≤(mask G R x).card := lo x xout
    omega
  exact (card_le_card sub).trans unique

/-- Every vertex outside the union has a neighbour in the common five-set.
At most two vertices there have exactly one neighbour in it. -/
theorem common_neighbours (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let F := S∩R
    let Z := (S∪R)ᶜ
    (∀ z∈Z,1≤(G.neighborFinset z∩F).card) ∧
    (Z.filter fun z => (G.neighborFinset z∩F).card=1).card≤2 := by
  classical
  intro S R F Z
  let P := S \ R
  let Q := R \ S
  let n (U : Finset V) (i : V) := (mask G U i).card
  let L (U : Finset V) := Uᶜ.filter fun z => n U z=2
  obtain ⟨ls,us⟩ := outside_counts G sat order mass cap four bad a da
  obtain ⟨lr,ur⟩ := outside_counts G sat order mass cap four bad b db
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have ns (z) : n S z=n F z+n P z := splitS ▸ mask_add G z F P cs
  have nr (z) : n R z=n F z+n Q z := splitR ▸ mask_add G z F Q cr
  have outside (z) (hz : z∈Z) : z∈Sᶜ ∧ z∈Rᶜ := by simpa only [Z,mem_compl,mem_union,not_or] using hz
  have small (z) : n P z≤1 ∨ n Q z≤1 := by
    by_cases h : 2≤n Q z
    · exact Or.inl (exclusive_bound G sat order mass cap four bad a b db five z h)
    · exact Or.inr (by omega)
  have bounds (z) (hz : z∈Z) : 2≤n S z ∧ 2≤n R z :=
    ⟨ls z (outside z hz).1,lr z (outside z hz).2⟩
  constructor
  · intro z hz
    have := bounds z hz; have := ns z; have := nr z; have := small z
    change 1≤n F z
    omega
  · have sub : Z.filter (fun z => n F z=1)⊆L S∪L R := by
      intro z hz
      obtain ⟨oz,h⟩ := mem_filter.mp hz
      have ⟨a',b'⟩ := bounds z oz
      have := ns z; have := nr z
      rcases small z with low|low
      · exact mem_union_left _ (mem_filter.mpr ⟨(outside z oz).1,by omega⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(outside z oz).2,by omega⟩)
    have h := (card_le_card sub).trans (card_union_le (L S) (L R))
    change (L S).card≤1 at us
    change (L R).card≤1 at ur
    change (Z.filter fun z => n F z=1).card≤2
    omega

#print axioms common_neighbours

/-- A third distinct high neighbourhood would have at least three neighbours
outside the first two, all using the at most two singleton rows. -/
theorem two_types_at_pair (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) (c : V) (dc : G.degree c=9) :
    G.neighborFinset c=G.neighborFinset a ∨ G.neighborFinset c=G.neighborFinset b := by
  classical
  by_contra! diff
  let S := G.neighborFinset a
  let R := G.neighborFinset b
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let W := S∪R
  let Z := Wᶜ
  let n (U : Finset V) (i : V) := (mask G U i).card
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  have sx : n S c=5 := FourPointCut86.high_intersection_five G sat order mass cap four c a dc da bad diff.1
  have rx : n R c=5 := FourPointCut86.high_intersection_five G sat order mass cap four c b dc db bad diff.2
  have ns : n S c=n F c+n P c := splitS ▸ mask_add G c F P cs
  have nr : n R c=n F c+n Q c := splitR ▸ mask_add G c F Q cr
  have small : 2≤n Q c → n P c≤1 := exclusive_bound G sat order mass cap four bad a b db five c
  have full : 4≤n F c := by omega
  have nw : n W c=n S c+n Q c := splitW ▸ mask_add G c S Q cw
  have part := mask_add G c W Z disjoint_compl_right
  rw [show W∪Z=univ from union_compl W] at part
  have total : (mask G univ c).card=9 := by simp [mask,dc]
  rw [total] at part
  change 9=n W c+n Z c at part
  obtain ⟨seen,unique⟩ := common_neighbours G sat order mass cap four bad a b da db five
  have sub : mask G Z c⊆Z.filter (fun z => n F z=1) := by
    intro z hz
    have oz := (mem_inter.mp hz).2
    have dis := mask_disjoint G sat.prop F ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
    have lim := card_le_card (show mask G F c∪mask G F z⊆F from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,show F.card=5 from five] at lim
    have pos : 1≤n F z := seen z oz
    change n F c+n F z≤5 at lim
    exact mem_filter.mpr ⟨oz,by omega⟩
  have upper : n Z c≤2 := (card_le_card sub).trans unique
  omega

#print axioms two_types_at_pair

/-- In a remaining obstruction the four high vertices realise exactly two
distinct neighbourhoods, with five common vertices. -/
theorem exactly_two_types (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∃ a∈A,∃ b∈A,G.neighborFinset a≠G.neighborFinset b ∧
      (G.neighborFinset a∩G.neighborFinset b).card=5 ∧
      ∀ c∈A,G.neighborFinset c=G.neighborFinset a ∨ G.neighborFinset c=G.neighborFinset b := by
  classical
  intro A
  change A.card=4 at four
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have da : G.degree a=9 := (mem_filter.mp ha).2
  have other : ∃ b∈A,G.neighborFinset a≠G.neighborFinset b := by
    by_contra! same
    have sub : A⊆univ.filter (fun x => G.neighborFinset x=G.neighborFinset a) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(same x hx).symm⟩
    exact bad (four_common_nines_cut G sat.prop order (by omega) a da (four ▸ card_le_card sub))
  obtain ⟨b,hb,ab⟩ := other
  have db : G.degree b=9 := (mem_filter.mp hb).2
  have five := FourPointCut86.high_intersection_five G sat order mass cap four a b da db bad ab
  exact ⟨a,ha,b,hb,ab,five,fun c hc => two_types_at_pair G sat order mass cap four bad a b da db five c (mem_filter.mp hc).2⟩

#print axioms exactly_two_types

omit [Fintype V] in
private theorem common_of_nonedge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {p q : V} (ne : p≠q) (no : ¬G.Adj p q) : ∃ t,G.Adj p t ∧ G.Adj q t := by
  classical
  obtain ⟨C,ip,iq,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : C.card=1 := by have size := cx.2; rw [card_insert_of_notMem ip] at size; omega
  obtain ⟨t,rfl⟩ := card_eq_one.mp one
  exact ⟨t,cx.1 (by simp) (by simp) (by simpa using ip),cy.1 (by simp) (by simp) (by simpa using iq)⟩

/-- Removing the high vertices and both neighbourhoods leaves a five-vertex
graph with an edge. Its edge count and degree deficit, plus the number of
missing exclusive cross pairs, sum to six. The graph determines cross
adjacency from neighbour sets in the core. Each common row is maximal
independent there. -/
theorem five_vertex_core (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let F := S∩R
    let P := S \ R
    let Q := R \ S
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    let e := ∑ q∈Q,(G.neighborFinset q∩P).card
    K.card=5 ∧ 1≤t ∧ t+(∑ z∈K,(8-G.degree z))+(16-e)=6 ∧
    (∀ p∈P,∀ q∈Q,G.Adj p q ↔ Disjoint (G.neighborFinset p∩K) (G.neighborFinset q∩K)) ∧
    (∀ f∈F,∀ z∈K, ¬G.Adj f z → ∃ w∈K,G.Adj f w ∧ G.Adj z w) := by
  classical
  intro A S R F P Q K t e
  let W := S∪R
  let Z := Wᶜ
  let n (U : Finset V) (z : V) := (mask G U z).card
  let δ (z : V) := 8-G.degree z
  change A.card=4 at four
  have da' (x) (h : x∈A) : G.degree x=9 := (mem_filter.mp h).2
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have az : A⊆Z := fun x hx => mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun hs => ia a ha x hx ((G.mem_neighborFinset _ _).mp hs))
    (fun hr => ia b hb x hx ((G.mem_neighborFinset _ _).mp hr))
  have types (x) (hx : x∈A) : G.neighborFinset x=S ∨ G.neighborFinset x=R :=
    two_types_at_pair G sat order mass cap four bad a b da db five x (da' x hx)
  have highIn (x) (hx : x∈A) : G.neighborFinset x⊆W := by
    rcases types x hx with eq|eq
    · rw [eq]; exact subset_union_left
    · rw [eq]; exact subset_union_right
  have noHigh {z h} (zk : z∈K) (ha : h∈A) : ¬G.Adj z h := fun adj =>
    mem_compl.mp (mem_sdiff.mp zk).1 (highIn h ha ((G.mem_neighborFinset _ _).mpr adj.symm))
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans db
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  change F.card=5 at five
  have p4 : P.card=4 := by have h := card_union_of_disjoint cs; rw [splitS,s9,five] at h; omega
  have q4 : Q.card=4 := by have h := card_union_of_disjoint cr; rw [splitR,r9,five] at h; omega
  have z9 : Z.card=9 := by
    have h := card_union_of_disjoint cw
    rw [splitW,s9,q4] at h
    change Wᶜ.card=9
    rw [card_compl,h,order]
  have k5 : K.card=5 := by change (Z \ A).card=5; rw [card_sdiff_of_subset az,z9,four]
  have splitZ : K∪A=Z := by rw [union_comm]; exact union_sdiff_of_subset az
  have ka : Disjoint K A := disjoint_left.mpr fun _ ik => (mem_sdiff.mp ik).2
  have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have isR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have isQ : Independent G Q := fun x hx y hy => isR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have fOutside {f} (hf : f∈F) : G.neighborFinset f⊆Z := fun x hx => mem_compl.mpr fun h =>
    (mem_union.mp h).elim (fun hs => isS f (mem_inter.mp hf).1 x hs ((G.mem_neighborFinset _ _).mp hx))
      (fun hr => isR f (mem_inter.mp hf).2 x hr ((G.mem_neighborFinset _ _).mp hx))
  have fMax (f) (hf : f∈F) (z) (zk : z∈K) (no : ¬G.Adj f z) : ∃ w∈K,G.Adj f w ∧ G.Adj z w := by
    have ne : f≠z := fun eq => mem_compl.mp (mem_sdiff.mp zk).1 (mem_union_left R (eq ▸ (mem_inter.mp hf).1))
    obtain ⟨w,fw,zw⟩ := common_of_nonedge G sat ne no
    exact ⟨w,mem_sdiff.mpr ⟨fOutside hf ((G.mem_neighborFinset _ _).mpr fw),fun wh => noHigh zk wh zw⟩,fw,zw⟩
  have cross (p) (hp : p∈P) (q) (hq : q∈Q) : G.Adj p q ↔ Disjoint (mask G K p) (mask G K q) := by
    refine ⟨mask_disjoint G sat.prop K,?_⟩
    intro dis
    by_contra no
    have ne : p≠q := fun eq => (mem_sdiff.mp hq).2 (eq ▸ (mem_sdiff.mp hp).1)
    obtain ⟨w,pw,qw⟩ := common_of_nonedge G sat ne no
    have out : w∈Z := mem_compl.mpr fun mem => (mem_union.mp mem).elim
      (fun hs => isS p (mem_sdiff.mp hp).1 w hs pw) (fun hr => isR q (mem_sdiff.mp hq).1 w hr qw)
    have wa : w∉A := by
      intro hi
      rcases types w hi with eq|eq
      · have h := (G.mem_neighborFinset _ _).mpr qw.symm; rw [eq] at h; exact (mem_sdiff.mp hq).2 h
      · have h := (G.mem_neighborFinset _ _).mpr pw.symm; rw [eq] at h; exact (mem_sdiff.mp hp).2 h
    have wk : w∈K := mem_sdiff.mpr ⟨out,wa⟩
    exact disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pw,wk⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qw,wk⟩)
  have highK (h) (hi : h∈A) : n K h=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz =>
    noHigh (mem_inter.mp hz).2 hi ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm)
  have induced := FiveHighParts.induced_volume G K
  change (∑ z∈K,n K z)=2*t at induced
  have zvol := volume_union G K A ka
  rw [splitZ,independent_zero G A ia] at zvol
  change (∑ z∈Z,n Z z)=(∑ z∈K,n K z)+0+2*(∑ z∈A,n K z) at zvol
  rw [sum_eq_zero highK,induced] at zvol
  have pos : 1≤t := by
    by_contra! zero
    have empty (z) (zk : z∈K) : n K z=0 := by
      have h := single_le_sum (f:=n K) (fun _ _ => Nat.zero_le _) zk
      omega
    obtain ⟨f,hf⟩ := card_pos.mp (show 0<F.card by omega)
    have all : Z⊆G.neighborFinset f := by
      rw [←splitZ]; apply union_subset
      · intro z zk
        by_contra no
        obtain ⟨w,wk,_,zw⟩ := fMax f hf z zk (fun e => no ((G.mem_neighborFinset _ _).mpr e))
        have h : 0<n K z := card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,wk⟩⟩
        have := empty z zk; omega
      · intro z za
        apply (G.mem_neighborFinset _ _).mpr
        apply SimpleGraph.Adj.symm
        apply (G.mem_neighborFinset _ _).mp
        rcases types z za with eq|eq
        · rw [eq]; exact (mem_inter.mp hf).1
        · rw [eq]; exact (mem_inter.mp hf).2
    have hi := card_le_card all
    rw [z9,G.card_neighborFinset_eq_degree] at hi
    have h : G.degree f=9 := by have := cap f; omega
    exact ia a ha f (mem_filter.mpr ⟨mem_univ _,h⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1)
  have weight : (∑ z∈Z,G.degree z)+(∑ z∈K,δ z)=76 := by
    have reg (z) (zk : z∈K) : G.degree z+δ z=8 := by
      have ne : G.degree z≠9 := fun h => (mem_sdiff.mp zk).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have := cap z; dsimp [δ]; omega
    have h := sum_congr (s₁:=K) rfl reg
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,k5] at h
    rw [←splitZ,sum_union ka,sum_congr (s₁:=A) rfl da',sum_const,Nat.nsmul_eq_mul,four]
    omega
  have eCap : e≤16 := by
    have h := sum_le_sum (s:=Q) fun z _ => card_le_card (inter_subset_right (s₁:=G.neighborFinset z) (s₂:=P))
    simp only [sum_const,Nat.nsmul_eq_mul,q4,p4] at h
    exact h
  have eq (q) (hq : q∈Q) : n S q=n P q := by
    have zero : mask G F q=∅ := eq_empty_iff_forall_notMem.mpr fun f hf =>
      isR q (mem_sdiff.mp hq).1 f (mem_inter.mp (mem_inter.mp hf).2).2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1)
    have nul : n F q=0 := by simp [n,zero]
    have h : n S q=n F q+n P q := splitS ▸ mask_add G q F P cs
    omega
  have w := volume_union G S Q cw
  rw [splitW,independent_zero G S isS,independent_zero G Q isQ] at w
  change (∑ z∈W,n W z)=0+0+2*(∑ q∈Q,n S q) at w
  rw [sum_congr rfl eq] at w
  change _=0+0+2*e at w
  have peel := volume_peel G W Z disjoint_compl_right
  rw [show W∪Z=univ from union_compl W] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at peel
  change 2*86+(∑ z∈Z,n Z z)=(∑ z∈W,n W z)+2*(∑ z∈Z,G.degree z) at peel
  exact ⟨k5,pos,by change t+(∑ z∈K,δ z)+(16-e)=6; omega,cross,fMax⟩

#print axioms five_vertex_core

end Erdos23AdjacentNine.FivePoint86
