import FourLow86

/-! Excluding three common neighbours of two degree-nine vertices at four high vertices and 86 edges. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.FourOverlapThree86
open private Independent mask mask_add mask_disjoint neighbor_independent volume_peel
  volume_union independent_zero FiveHighParts.missing_cross from AdjacentNine
open private FourLow86.root_budget from FourLow86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An outside vertex not adjacent to either root sees at least four neighbours of
each root, except that the other root itself is excluded from the pair switch. -/
private theorem pair_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (three : (G.neighborFinset b ∩ G.neighborFinset a).card=3)
    (z : V) (oz : z∉G.neighborFinset a) (nz : ¬G.Adj b z) (ne : b≠z) :
    4≤(mask G (G.neighborFinset a) z).card := by
  classical
  let S := G.neighborFinset a
  let d := ∑ v∈Sᶜ, (8-G.degree v)
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ob : b∈Sᶜ := mem_compl.mpr fun hb => ia a (by simp [da]) b (by simp [db])
    ((G.mem_neighborFinset _ _).mp hb)
  have ins : Independent G {b,z} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact G.loopless.irrefl _
    · exact nz
    · exact fun e => nz e.symm
    · exact G.loopless.irrefl _
  have h := (FourLow86.root_budget G sat order mass cap four bad a da).2 {b,z}
    (insert_subset ob (singleton_subset_iff.mpr (mem_compl.mpr oz))) ins
  simp only [sum_pair ne,db,three] at h
  change 9+G.degree z+d≤4+2*(3+(mask G S z).card) at h
  have defZ : 8-G.degree z≤d := single_le_sum (f:=fun v => 8-G.degree v) (fun _ _ => Nat.zero_le _) (mem_compl.mpr oz)
  change 4≤(mask G S z).card
  omega

/-- If two degree-nine vertices have three common neighbours, the graph has a
cut losing at most seventeen undirected edges. -/
theorem overlap_three_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (three : (G.neighborFinset a ∩ G.neighborFinset b).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let S := G.neighborFinset a
  let R := G.neighborFinset b
  let F := S∩R
  let P := S\R
  let Q := R\S
  let W := S∪R
  let Z := Wᶜ
  let n (U : Finset V) (z : V) := (mask G U z).card
  let e := ∑ q∈Q,n P q
  let δ (z : V) := 8-G.degree z
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans db
  change F.card=3 at three
  have rev : (R∩S).card=3 := by rw [inter_comm]; exact three
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  have p6 : P.card=6 := by have h := card_union_of_disjoint cs; rw [splitS,s9,three] at h; omega
  have q6 : Q.card=6 := by have h := card_union_of_disjoint cr; rw [splitR,r9,three] at h; omega
  have z7 : Z.card=7 := by
    have h := card_union_of_disjoint cw
    rw [splitW,s9,q6] at h
    simp [Z,card_compl,h,order]
  have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have isR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have isQ : Independent G Q := fun x hx y hy => isR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have ns (z) : n S z=n F z+n P z := splitS ▸ mask_add G z F P cs
  have nr (z) : n R z=n F z+n Q z := splitR ▸ mask_add G z F Q cr
  -- At most four vertices of Z can exceed degree eight.
  have wZ : (∑ z∈Z,G.degree z)≤60 := by
    have lim := sum_le_sum (s:=Z) fun z _ => show G.degree z≤8+(if G.degree z=9 then 1 else 0) by
      have bound := cap z; split <;> omega
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,z7,sum_boole,Nat.cast_id] at lim
    have sub : Z.filter (fun z => G.degree z=9)⊆univ.filter (fun z => G.degree z=9) :=
      filter_subset_filter _ (subset_univ _)
    have size := card_le_card sub
    omega
  have dense : 26≤e := by
    have eq (q) (hq : q∈Q) : n S q=n P q := by
      have zero : mask G F q=∅ := eq_empty_iff_forall_notMem.mpr fun f hf =>
        isR q (mem_sdiff.mp hq).1 f (mem_inter.mp (mem_inter.mp hf).2).2
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1)
      have nul : n F q=0 := by simp [n,zero]
      have := ns q; omega
    have w := volume_union G S Q cw
    rw [splitW,independent_zero G S isS,independent_zero G Q isQ] at w
    change (∑ z∈W,n W z)=0+0+2*(∑ q∈Q,n S q) at w
    rw [sum_congr rfl eq] at w
    change _=0+0+2*e at w
    have v := volume_peel G W Z disjoint_compl_right
    rw [show W∪Z=univ from union_compl W] at v
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at v
    change 2*86+_=(∑ z∈W,n W z)+2*(∑ z∈Z,G.degree z) at v
    omega
  have inZ (z) (hz : z∈Z) : z∉S ∧ z∉R := by
    simpa only [Z,W,mem_compl,mem_union,not_or] using hz
  have independentZ : Independent G Z := by
    intro x hx y hy xy
    have hits (z t : V) (hz : z∈Z) (ht : t∈Z) (zt : G.Adj z t) :
        4≤n F z+n P z ∧ 4≤n F z+n Q z := by
      have az : a≠z := by rintro rfl; exact (inZ t ht).1 ((G.mem_neighborFinset _ _).mpr zt)
      have bz : b≠z := by rintro rfl; exact (inZ t ht).2 ((G.mem_neighborFinset _ _).mpr zt)
      rw [← ns,← nr]
      exact ⟨pair_bound G sat order mass cap four bad a b da db rev z (inZ z hz).1
        (fun h => (inZ z hz).2 ((G.mem_neighborFinset _ _).mpr h)) bz,
        pair_bound G sat order mass cap four bad b a db da three z (inZ z hz).2
        (fun h => (inZ z hz).1 ((G.mem_neighborFinset _ _).mpr h)) az⟩
    have ⟨xp,xq⟩ := hits x y hx hy xy
    have ⟨yp,yq⟩ := hits y x hy hx xy.symm
    have common := card_le_card (show mask G F x ∪ mask G F y ⊆ F from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop F xy),three] at common
    change n F x+n F y≤3 at common
    let B : FiveHighParts V := ⟨S,R,∅,∅⟩
    have holes := (FiveHighParts.missing_cross G B sat.prop x).2 y xy
    change e+n P x*n Q x+n P y*n Q y≤P.card*Q.card at holes
    rw [p6,q6] at holes
    have lower (z) (k : ℕ) (p : k≤n P z) (q : k≤n Q z) : k*k≤n P z*n Q z := Nat.mul_le_mul p q
    by_cases fx : n F x=0
    · have := lower x 4 (by omega) (by omega); omega
    by_cases fy : n F y=0
    · have := lower y 4 (by omega) (by omega); omega
    have bothX := lower x 2 (by omega) (by omega)
    have bothY := lower y 2 (by omega) (by omega)
    rcases (show n F x≤1 ∨ n F y≤1 by omega) with low|low
    · have := lower x 3 (by omega) (by omega); omega
    · have := lower y 3 (by omega) (by omega); omega
  -- Every common neighbour must then be adjacent to all seven vertices of Z.
  have touch (f) (hf : f∈F) : Z⊆G.neighborFinset f := by
    intro z hz
    apply (G.mem_neighborFinset _ _).mpr
    have ne : f≠z := fun eq => (inZ z hz).1 (eq ▸ (mem_inter.mp hf).1)
    by_contra no
    obtain ⟨C,iz,if',cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
    have one : C.card=1 := by have size := cx.2; rw [card_insert_of_notMem iz] at size; omega
    obtain ⟨t,rfl⟩ := card_eq_one.mp one
    have ft : G.Adj f t := cx.1 (by simp) (by simp) (by simpa using iz)
    have zt : G.Adj z t := cy.1 (by simp) (by simp) (by simpa using if')
    have ot : t∈Z := mem_compl.mpr fun h => (mem_union.mp h).elim
      (fun hs => isS f (mem_inter.mp hf).1 t hs ft) (fun hr => isR f (mem_inter.mp hf).2 t hr ft)
    exact independentZ z hz t ot zt
  have degF (f) (hf : f∈F) : 7≤G.degree f := by
    have h := card_le_card (touch f hf); rwa [z7,G.card_neighborFinset_eq_degree] at h
  have diff : R≠S := by intro eq; rw [eq,inter_self,s9] at rev; omega
  have dS := (FourLow86.distinct_high_overlap G sat order mass cap four bad a da b db diff).2 rev
  have dR := (FourLow86.distinct_high_overlap G sat order mass cap four bad b db a da (Ne.symm diff)).2 three
  have weight := (FourLow86.root_budget G sat order mass cap four bad a da).1
  change (∑ z∈S,G.degree z)=64+(∑ z∈Sᶜ,δ z) at weight
  change (∑ z∈Sᶜ,δ z)≤1 at dS
  change (∑ z∈Rᶜ,δ z)≤1 at dR
  have df := sum_le_sum (s:=F) degF
  simp only [sum_const,Nat.nsmul_eq_mul,three] at df
  have dp := sum_le_sum_of_subset (f:=δ) (show P⊆Rᶜ from fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
  have floor := sum_le_sum (s:=P) fun z _ => show 8≤G.degree z+δ z by dsimp [δ]; omega
  simp only [sum_const,Nat.nsmul_eq_mul,p6,sum_add_distrib] at floor
  have split := sum_union (f:=fun z => G.degree z) cs
  rw [splitS] at split
  omega

#print axioms overlap_three_cut

/-- Thus distinct high neighbourhoods in any remaining four-high obstruction
intersect in precisely four or five vertices. -/
theorem four_or_five (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (different : G.neighborFinset a≠G.neighborFinset b) :
    let k := (G.neighborFinset a ∩ G.neighborFinset b).card
    k=4 ∨ k=5 := by
  classical
  intro k
  have h := (FourLow86.distinct_high_overlap G sat order mass cap four bad b db a da different).1
  change k=3 ∨ k=4 ∨ k=5 at h
  rcases h with three|four'|five
  · exact (bad (overlap_three_cut G sat order mass cap four a b da db three)).elim
  · exact Or.inl four'
  · exact Or.inr five

#print axioms four_or_five

end Erdos23AdjacentNine.FourOverlapThree86
