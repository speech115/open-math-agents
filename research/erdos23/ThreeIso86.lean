import TwoEdge86

/-! A cut losing at most seventeen edges in the four-high, 86-edge case. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.ThreeIso86
open private Independent mask mask_add neighbor_independent volume_peel independent_zero
  mask_disjoint split_row_coloring FiveHighParts.induced_volume FiveHighParts.missing_cross from AdjacentNine
open private extend_sparse_rows opposite from FourEdgeCore86
open private outside_counts from FivePoint86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
/-- With positive internal degrees, six incidences on five vertices leave one
vertex of degree two and four vertices of degree one. -/
private theorem one_extra (K : Finset V) (d : V → ℕ) (five : K.card=5)
    (six : (∑ x∈K,d x)=6) (pos : ∀ x∈K,1≤d x) :
    ∃ u∈K,∀ x∈K,d x=1+(if x=u then 1 else 0) := by
  classical
  obtain ⟨u,uk,du⟩ : ∃ u∈K,2≤d u := by
    by_contra! low
    have h := sum_le_sum (s:=K) (fun x hx => show d x≤1 by have := low x hx; omega)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,five,six] at h
    omega
  let b (x : V) := 1+(if x=u then 1 else 0)
  have le (x) (xk : x∈K) : b x≤d x := by
    by_cases eq : x=u
    · subst x; simpa [b] using du
    · simpa [b,eq] using pos x xk
  have eq : (∑ x∈K,b x)=(∑ x∈K,d x) := by simp [b,sum_add_distrib,uk,five,six]
  exact ⟨u,uk,fun x hx => ((sum_eq_sum_iff_of_le le).mp eq x hx).symm⟩

/-- Every edge meets the complement of a neighbourhood. Counting there gives
a smaller bound for a row containing the unique degree-two vertex. -/
private theorem row_bound (ht : G.CliqueFree 3) (K : Finset V) (u : V) (five : K.card=5)
    (vol : (∑ z∈K,(mask G K z).card)=6)
    (degrees : ∀ z∈K,(mask G K z).card=1+(if z=u then 1 else 0)) (uk : u∈K) (f : V) :
    (mask G K f).card+(if G.Adj u f then 1 else 0)≤3 := by
  classical
  let I := mask G K f
  let C := K \ I
  have sub : I⊆K := inter_subset_right
  have dis : Disjoint I C := Finset.disjoint_left.mpr fun _ hi hc => (mem_sdiff.mp hc).2 hi
  have union : I∪C=K := union_sdiff_of_subset sub
  have ind : Independent G I := fun x hx y hy => neighbor_independent G ht f x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have floor := volume_peel G I C dis
  rw [union,vol,independent_zero G I ind] at floor
  rw [sum_congr rfl (fun x hx => degrees x (mem_sdiff.mp hx).1)] at floor
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,sum_ite_eq'] at floor
  change 6+_=0+2*(C.card+(if u∈C then 1 else 0)) at floor
  have size := card_union_of_disjoint dis
  rw [union,five] at size
  have mem : u∈C ↔ ¬G.Adj u f := by simp [C,I,mask,uk,adj_comm]
  change I.card+_≤3
  by_cases edge : G.Adj u f
  · have out : u∉C := fun h => mem.mp h edge
    rw [if_neg out] at floor; rw [if_pos edge]; omega
  · have inside := mem.mpr edge
    rw [if_pos inside] at floor; rw [if_neg edge]; omega

private theorem geometry (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let W := S∪R
    let Z := Wᶜ
    let F := S∩R
    let P := S \ R
    let Q := R \ S
    let n (U : Finset V) (x : V) := (mask G U x).card
    A⊆Z ∧ (∀ x∈A,G.neighborFinset x=S ∨ G.neighborFinset x=R) ∧
    (∀ x∈A,G.neighborFinset x⊆W) ∧ Disjoint S Q ∧ Independent G S ∧ Independent G R ∧
    (∀ f∈F,G.neighborFinset f⊆Z) ∧ K.card=5 ∧ K∪A=Z ∧ Disjoint K A ∧ P.card=4 ∧ Q.card=4 ∧
    (∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x) ∧
    (∀ x,n S x=n F x+n P x) ∧ (∀ x,n R x=n F x+n Q x) := by
  classical
  intro A S R K W Z F P Q n
  change A.card=4 at four
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have az : A⊆Z := fun x hx => mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun hs => ia a ha x hx ((G.mem_neighborFinset _ _).mp hs))
    (fun hr => ia b hb x hx ((G.mem_neighborFinset _ _).mp hr))
  have types (x) (hx : x∈A) : G.neighborFinset x=S ∨ G.neighborFinset x=R :=
    FivePoint86.two_types_at_pair G sat order mass cap four bad a b da db five x (mem_filter.mp hx).2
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
  have fOutside {f} (hf : f∈F) : G.neighborFinset f⊆Z := fun x hx => mem_compl.mpr fun h =>
    (mem_union.mp h).elim (fun hs => isS f (mem_inter.mp hf).1 x hs ((G.mem_neighborFinset _ _).mp hx))
      (fun hr => isR f (mem_inter.mp hf).2 x hr ((G.mem_neighborFinset _ _).mp hx))

  have part (x) (xk : x∈K) : G.degree x=n F x+n P x+n Q x+n K x := by
    have ns : n S x=n F x+n P x := splitS ▸ mask_add G x F P cs
    have nw : n W x=n S x+n Q x := splitW ▸ mask_add G x S Q cw
    have nz : n Z x=n K x+n A x := splitZ ▸ mask_add G x K A ka
    have za : n A x=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun h hh =>
      noHigh xk (mem_inter.mp hh).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hh).1))
    have whole := mask_add G x W Z disjoint_compl_right
    rw [show W∪Z=univ from union_compl W] at whole
    have total : (mask G univ x).card=G.degree x := by simp [mask]
    rw [total] at whole
    change G.degree x=n W x+n Z x at whole
    omega
  exact ⟨az,types,highIn,cw,isS,isR,fun _ hf => fOutside hf,k5,splitZ,ka,p4,q4,part,
    fun x => splitS ▸ mask_add G x F P cs,fun x => splitR ▸ mask_add G x F Q cr⟩

/-- A counterexample cannot have all five core vertices incident to edges. -/
theorem exists_isolate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    ∃ z∈K,(G.neighborFinset z∩K).card=0 := by
  classical
  intro A S R K
  let t := (G.induce (K : Set V)).edgeFinset.card
  by_contra! noIso
  let W := S∪R
  let Z := Wᶜ
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let n (U : Finset V) (x : V) := (mask G U x).card
  let e := ∑ q∈Q,n P q
  let M := 16-e
  let δ (z : V) := 8-G.degree z
  let D := ∑ z∈K,δ z
  obtain ⟨az,types,highIn,cw,isS,isR,fOutside,k5,splitZ,ka,p4,q4,part,srow,rrow⟩ :=
    geometry G sat order mass cap four bad a b da db five
  change K∪A=Z at splitZ
  change K.card=5 at k5
  change P.card=4 at p4
  change Q.card=4 at q4
  change ∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x at part
  change A.card=4 at four
  change F.card=5 at five
  have three := TwoEdge86.three_edges G sat order mass cap four bad a b da db five
  change t=3 at three
  have vol := FiveHighParts.induced_volume G K
  change (∑ z∈K,n K z)=2*t at vol
  rw [three] at vol
  obtain ⟨u,uk,shape⟩ := one_extra K (n K) k5 vol (fun z hz => Nat.pos_of_ne_zero (noIso z hz))
  have du : n K u=2 := by simpa using shape u uk
  have balance := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).2.2.1
  change t+D+M=6 at balance
  have budget := (FourEdgeCore86.sparse_core_budget G sat order mass cap four bad a b da db five).1
  change 2+M≤t at budget
  -- Each common vertex has at most four neighbours outside K. When it sees u
  -- its degree deficit is at least two, and otherwise it is at least one.
  have per (f) (hf : f∈F) : 1+(if G.Adj u f then 1 else 0)≤δ f := by
    have row := row_bound G sat.prop K u k5 vol shape uk f
    change n K f+_≤3 at row
    have inside : n Z f=G.degree f := by
      change (G.neighborFinset f∩Z).card=_
      rw [inter_eq_left.mpr (fOutside f hf),G.card_neighborFinset_eq_degree]
    have pieces : n Z f=n K f+n A f := splitZ ▸ mask_add G f K A ka
    have highs : n A f≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset f) (s₂:=A))).trans_eq four
    dsimp only [δ]; omega
  have bound := sum_le_sum per
  have incid : (∑ f∈F,if G.Adj u f then 1 else 0)=n F u := by
    simp only [sum_boole]
    change (F.filter (G.Adj u)).card=(G.neighborFinset u∩F).card
    apply congrArg Finset.card
    ext x
    simp [mem_filter,and_comm]
  simp only [sum_add_distrib,incid,sum_const,Nat.nsmul_eq_mul,mul_one,five] at bound
  have disFK : Disjoint F K := Finset.disjoint_left.mpr fun _ hf hk =>
    mem_compl.mp (mem_sdiff.mp hk).1 (mem_union_left R (mem_inter.mp hf).1)
  have total : (∑ z,δ z)=8 := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1.trans (by rw [four])
  have spent := sum_le_sum_of_subset (f:=δ) (subset_univ (F∪K))
  rw [sum_union disFK,total] at spent
  change (∑ f∈F,δ f)+D≤8 at spent
  have common : n F u≤M := by omega
  have uS : u∈Sᶜ := mem_compl.mpr fun h => mem_compl.mp (mem_sdiff.mp uk).1 (mem_union_left R h)
  have uR : u∈Rᶜ := mem_compl.mpr fun h => mem_compl.mp (mem_sdiff.mp uk).1 (mem_union_right S h)
  have sLow := (outside_counts G sat order mass cap four bad a da).1 u uS
  have rLow := (outside_counts G sat order mass cap four bad b db).1 u uR
  have ns : n S u=n F u+n P u := srow u
  have nr : n R u=n F u+n Q u := rrow u
  change 2≤n S u at sLow
  change 2≤n R u at rLow
  have ppos : 1≤n P u := by omega
  have qpos : 1≤n Q u := by omega
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have rect := (FiveHighParts.missing_cross G B sat.prop u).1
  change e+n P u*n Q u≤P.card*Q.card at rect
  rw [p4,q4] at rect
  have product : n P u*n Q u≤M := by change _≤16-e; omega
  have lp : n P u≤n P u*n Q u := by simpa using Nat.mul_le_mul_left (n P u) qpos
  have lq : n Q u≤n P u*n Q u := by simpa using Nat.mul_le_mul_right (n Q u) ppos
  have degree := part u uk
  have deficit := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) uk
  change 8-G.degree u≤D at deficit
  omega

#print axioms exists_isolate

/-- Two isolates would leave all three edges on just three vertices. -/
private theorem at_most_one (ht : G.CliqueFree 3) (K : Finset V) (five : K.card=5)
    (vol : (∑ x∈K,(mask G K x).card)=6) {z w : V} (zk : z∈K) (wk : w∈K)
    (hz : (mask G K z).card=0) (hw : (mask G K w).card=0) : w=z := by
  classical
  by_contra diff
  let I : Finset V := {w,z}
  let T := K \ I
  have sub : I⊆K := insert_subset wk (singleton_subset_iff.mpr zk)
  have dis : Disjoint T I := Finset.disjoint_left.mpr fun _ xt xi => (mem_sdiff.mp xt).2 xi
  have split : T∪I=K := sdiff_union_of_subset sub
  have size : T.card=3 := by change (K \ {w,z}).card=3; rw [card_sdiff_of_subset sub,five,card_pair diff]
  have peel := volume_peel G T I dis
  rw [split,vol] at peel
  have zero : (∑ x∈I,(mask G K x).card)=0 := by change (∑ x∈{w,z},_)=_; rw [sum_pair diff,hw,hz]
  rw [zero] at peel
  have tri : (G.induce (T : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn
  have bound := tri.card_edgeFinset_le
  have orderT : Fintype.card (T : Set V)=3 := (Fintype.card_coe T).trans size
  simp only [orderT] at bound
  change (G.induce (T : Set V)).edgeFinset.card≤2 at bound
  have edges := FiveHighParts.induced_volume G T
  change (∑ x∈T,(mask G T x).card)=2*(G.induce (T : Set V)).edgeFinset.card at edges
  omega

/-- The isolate has degree seven. Of the four other core vertices exactly one
has degree seven; the other three have degree eight in the original graph. -/
theorem residual_degrees (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    ∃ z∈K,(G.neighborFinset z∩K).card=0 ∧ G.degree z=7 ∧
      (∀ w∈K,(G.neighborFinset w∩K).card=0 → w=z) ∧
      ∃ v∈K.erase z,G.degree v=7 ∧ ∀ x∈(K.erase z).erase v,G.degree x=8 := by
  classical
  intro A S R K
  let t := (G.induce (K : Set V)).edgeFinset.card
  obtain ⟨z,zk,iso⟩ := exists_isolate G sat order mass cap four bad a b da db five
  change z∈K at zk
  change (G.neighborFinset z∩K).card=0 at iso
  have three := TwoEdge86.three_edges G sat order mass cap four bad a b da db five
  change t=3 at three
  have core := FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five
  have fiveK : K.card=5 := core.1
  let δ (x : V) := 8-G.degree x
  have data := TwoEdge86.isolated_neighbours G sat order mass cap four bad a b da db five
    (show t≤3 by omega) z zk iso
  have eq := core.2.2.1
  rw [data.2.1] at eq
  change t+(∑ x∈K,δ x)+(16-15)=6 at eq
  have degZ := data.2.2.1
  have vol := FiveHighParts.induced_volume G K
  change (∑ x∈K,(mask G K x).card)=2*t at vol
  rw [three] at vol
  refine ⟨z,zk,iso,degZ,fun w wk zero => at_most_one G sat.prop K fiveK vol zk wk iso zero,?_⟩
  let T := K.erase z
  have rem := sum_erase_add K δ zk
  have dz : δ z=1 := by dsimp [δ]; rw [degZ]
  change (∑ x∈T,δ x)+δ z=_ at rem
  have one : (∑ x∈T,δ x)=1 := by omega
  have low (x) (xk : x∈K) : G.degree x≤8 := by
    have bound := cap x
    have ne : G.degree x≠9 := fun h => (mem_sdiff.mp xk).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  obtain ⟨v,vt,pos⟩ : ∃ v∈T,0<δ v := by
    by_contra! none
    have zero := sum_eq_zero (s:=T) (f:=δ) (fun x hx => Nat.eq_zero_of_le_zero (none x hx))
    omega
  have cost := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) vt
  have dv : δ v=1 := by omega
  have degV : G.degree v=7 := by dsimp [δ] at dv; omega
  refine ⟨v,vt,degV,?_⟩
  intro x hx
  have rest := sum_erase_add T δ vt
  have allZero : (∑ i∈T.erase v,δ i)=0 := by omega
  have dx := (sum_eq_zero_iff.mp allZero) x hx
  have lx := low x (mem_erase.mp (mem_erase.mp hx).2).2
  change 8-G.degree x=0 at dx
  omega

#print axioms residual_degrees

/-- Add an independent set to a proper colouring, with an individual allowance
for each vertex according to the number of neighbours already coloured. -/
private theorem extend_rows (U I : Finset V) (sub : I⊆U) (ind : Independent G I)
    (c : V → Bool) (proper : ∀ x∈U \ I,∀ y∈U \ I,G.Adj x y → c x≠c y)
    (b : V → ℕ) (bound : ∀ x∈I,(mask G (U \ I) x).card≤2*b x+1) :
    ∃ d : V → Bool,lossOn G U d≤2*(∑ x∈I,b x) := by
  classical
  let T := U \ I
  let L := T.filter fun x => c x=true
  let R := T.filter fun x => c x=false
  have sep : Disjoint L R := disjoint_left.mpr fun x hl hr => by
    have := (mem_filter.mp hl).2; have := (mem_filter.mp hr).2; simp_all
  have split : L∪R=T := by
    ext x; simp only [L,R,mem_union,mem_filter]; cases c x <;> simp
  have li : Independent G L := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have ri : Independent G R := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have dis : Disjoint (L∪R) I := by rw [split]; exact disjoint_left.mpr fun x hx => (mem_sdiff.mp hx).2
  obtain ⟨d,loss⟩ := split_row_coloring G L R I sep dis li ind
  have union : T∪I=U := by rw [union_comm]; exact union_sdiff_of_subset sub
  rw [split,union] at loss
  have zero : (∑ x∈R,(mask G R x).card)=0 := sum_eq_zero fun x hx => card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy => ri x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have limit := sum_le_sum (s:=I) (fun x hx => show min (mask G L x).card (mask G R x).card≤b x by
    have eq := mask_add G x L R sep; rw [split] at eq
    have := bound x hx; change (mask G T x).card≤2*b x+1 at this; omega)
  exact ⟨d,by omega⟩


set_option maxHeartbeats 2200000 in
/-- At 86 edges, four vertices of maximum degree nine guarantee the target cut. -/
theorem four_high_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨a,ha,b,hb,_,five,_⟩ := FivePoint86.exactly_two_types G sat order mass cap four bad
  have da : G.degree a=9 := (mem_filter.mp ha).2
  have db : G.degree b=9 := (mem_filter.mp hb).2
  let S := G.neighborFinset a
  let R := G.neighborFinset b
  let K := (S∪R)ᶜ \ A
  let W := S∪R
  let Z := Wᶜ
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let n (U : Finset V) (x : V) := (mask G U x).card
  obtain ⟨az,types,highIn,cw,isS,isR,fOutside,k5,splitZ,ka,p4,q4,part,srow,rrow⟩ :=
    geometry G sat order mass cap four bad a b da db five
  change K∪A=Z at splitZ
  change K.card=5 at k5
  change P.card=4 at p4
  change Q.card=4 at q4
  change ∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x at part
  change A.card=4 at four
  change F.card=5 at five
  obtain ⟨z,zk,iso,dz,unique,v,vt,dv,others⟩ := residual_degrees G sat order mass cap four bad a b da db five
  change z∈K at zk
  change v∈K.erase z at vt
  change ∀ x∈(K.erase z).erase v,G.degree x=8 at others
  change ∀ w∈K,n K w=0 → w=z at unique
  have three := TwoEdge86.three_edges G sat order mass cap four bad a b da db five
  have data := TwoEdge86.isolated_neighbours G sat order mass cap four bad a b da db five three.le z zk iso
  obtain ⟨p,hp,q,hq,_,nb⟩ := data.2.2.2
  change G.neighborFinset z=F∪{p,q} at nb
  let T := K.erase z
  have t4 : T.card=4 := by change (K.erase z).card=4; rw [card_erase_of_mem zk,k5]
  have unlinked {x} (xk : x∈K) : ¬G.Adj z x := by
    intro adj
    have pos : 0<n K z := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,xk⟩⟩
    change n K z=0 at iso; omega
  have intoT {x} (xk : x∈K) : mask G K x⊆T := fun y hy => mem_erase.mpr ⟨fun eq =>
    unlinked xk (eq ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm),(mem_inter.mp hy).2⟩
  have along {x y : V} (xk : x∈K) (yk : y∈K) (xy : G.Adj x y) :
      (0<n P x ∧ n Q x=0 ∧ n P y=0 ∧ 0<n Q y) ∨ (n P x=0 ∧ 0<n Q x ∧ 0<n P y ∧ n Q y=0) := by
    have xt : x∈T := mem_erase.mpr ⟨fun eq => unlinked yk (eq ▸ xy),xk⟩
    have yt : y∈T := mem_erase.mpr ⟨fun eq => unlinked xk (eq ▸ xy.symm),yk⟩
    have apart (U : Finset V) : n U x+n U y≤U.card := by
      have h := card_le_card (show mask G U x∪mask G U y⊆U from union_subset inter_subset_right inter_subset_right)
      rwa [card_union_of_disjoint (mask_disjoint G sat.prop U xy)] at h
    have coreBound := card_le_card (union_subset (intoT xk) (intoT yk))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop K xy),t4] at coreBound
    change n K x+n K y≤4 at coreBound
    have sumDeg : 15≤G.degree x+G.degree y := by
      by_cases xv : x=v
      · subst x; rw [dv,others y (mem_erase.mpr ⟨xy.ne.symm,yt⟩)]
      by_cases yv : y=v
      · subst y; rw [dv,others x (mem_erase.mpr ⟨xv,xt⟩)]
      · rw [others x (mem_erase.mpr ⟨xv,xt⟩),others y (mem_erase.mpr ⟨yv,yt⟩)]; decide
    have fx := apart F
    have dx := part x xk
    have dy := part y yk
    let B : FiveHighParts V := ⟨S,R,∅,∅⟩
    have holes := (FiveHighParts.missing_cross G B sat.prop x).2 y xy
    change (∑ j∈Q,(G.neighborFinset j∩P).card)+n P x*n Q x+n P y*n Q y≤P.card*Q.card at holes
    have e : (∑ j∈Q,(G.neighborFinset j∩P).card)=15 := data.2.1
    rw [e,p4,q4] at holes
    exact opposite (d:=1) (m:=1) (by simpa only [p4] using apart P)
      (by simpa only [q4] using apart Q) (by omega) (by omega) (by decide)
  let I : Finset V := {z}
  have oneSide (x) (xz : x∈Z) (keep : x∉I) : n P x=0 ∨ n Q x=0 := by
    by_cases h : x∈A
    · rcases types x h with eq|eq
      · right; change (G.neighborFinset x∩Q).card=0; rw [eq,disjoint_iff_inter_eq_empty.mp cw,card_empty]
      · left; change (G.neighborFinset x∩P).card=0
        have dis : Disjoint R P := Finset.disjoint_left.mpr fun y yr yp => (mem_sdiff.mp yp).2 yr
        rw [eq,disjoint_iff_inter_eq_empty.mp dis,card_empty]
    have xk : x∈K := mem_sdiff.mpr ⟨xz,h⟩
    have pos : 0<n K x := Nat.pos_of_ne_zero fun zero => keep (mem_singleton.mpr (unique x xk zero))
    obtain ⟨y,hy⟩ := card_pos.mp pos
    have al := along xk (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    omega
  have isQ : Independent G Q := fun x hx y hy => isR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  -- Colour P and Q oppositely. Each outside vertex takes the colour opposite
  -- its exclusive neighbours, and the two ends of every outside edge differ.
  let c (x : V) := decide (x∈P ∨ (x∈Z ∧ n P x=0))
  have blocks {x} (hx : x∈Fᶜ) : x∈P ∨ x∈Q ∨ x∈Z := by
    change x∈S \ R ∨ x∈R \ S ∨ x∈(S∪R)ᶜ
    change x∈(S∩R)ᶜ at hx
    simp only [mem_sdiff,mem_compl,mem_inter,mem_union] at hx ⊢; tauto
  have zNotP {x} (xz : x∈Z) : x∉P := fun h => mem_compl.mp xz (mem_union_left R (mem_sdiff.mp h).1)
  have pColor {x} (xp : x∈P) : c x=true := by simp [c,xp]
  have qColor {x} (xq : x∈Q) : c x=false := by
    have xp : x∉P := fun h => (mem_sdiff.mp xq).2 (mem_sdiff.mp h).1
    have xz : x∉Z := fun h => mem_compl.mp h (mem_union_right S (mem_sdiff.mp xq).1)
    simp [c,xp,xz]
  have zColor {x} (xz : x∈Z) : c x=decide (n P x=0) := by simp [c,zNotP xz,xz]
  have fromP {x y} (xp : x∈P) (yf : y∈Fᶜ) (xy : G.Adj x y) : c x≠c y := by
    rw [pColor xp]
    rcases blocks yf with yp|yq|yz
    · exact (isS x (mem_sdiff.mp xp).1 y (mem_sdiff.mp yp).1 xy).elim
    · simp [qColor yq]
    · have pos : 0<n P y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xp⟩⟩
      simp [zColor yz,pos.ne']
  have fromQ {x y} (xq : x∈Q) (yf : y∈Fᶜ) (keep : y∉I) (xy : G.Adj x y) : c x≠c y := by
    rw [qColor xq]
    rcases blocks yf with yp|yq|yz
    · simp [pColor yp]
    · exact (isQ x xq y yq xy).elim
    · have pos : 0<n Q y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xq⟩⟩
      simp [zColor yz,(oneSide y yz keep).resolve_right pos.ne']
  have proper (x) (hx : x∈Fᶜ \ I) (y) (hy : y∈Fᶜ \ I) (xy : G.Adj x y) : c x≠c y := by
    obtain ⟨xf,xkeep⟩ := mem_sdiff.mp hx; obtain ⟨yf,ykeep⟩ := mem_sdiff.mp hy
    rcases blocks xf with xp|xq|xz
    · exact fromP xp yf xy
    · exact fromQ xq yf ykeep xy
    rcases blocks yf with yp|yq|yz
    · exact Ne.symm (fromP yp xf xy.symm)
    · exact Ne.symm (fromQ yq xf xkeep xy.symm)
    have xk : x∈K := mem_sdiff.mpr ⟨xz,fun h => mem_compl.mp yz (highIn x h ((G.mem_neighborFinset _ _).mpr xy))⟩
    have yk : y∈K := mem_sdiff.mpr ⟨yz,fun h => mem_compl.mp xz (highIn y h ((G.mem_neighborFinset _ _).mpr xy.symm))⟩
    rw [zColor xz,zColor yz]
    rcases along xk yk xy with h|h
    · simp [h.1.ne',h.2.2.1]
    · simp [h.1,h.2.2.1.ne']

  have zf : z∉F := fun hf => mem_compl.mp (mem_sdiff.mp zk).1 (mem_union_left R (mem_inter.mp hf).1)
  have fi : Independent G F := fun x hx y hy => isS x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have zi : Independent G I := fun x hx y hy => by
    rw [mem_singleton.mp hx,mem_singleton.mp hy]; exact G.loopless.irrefl z
  -- If each common vertex has degree at most seven, add z first. Only its two
  -- exclusive neighbours are coloured then. The five common vertices cost at most fifteen.
  by_cases small : ∀ f∈F,G.degree f≤7
  · have narrow (x) (hx : x∈I) : (mask G (Fᶜ \ I) x).card≤3 := by
      rw [mem_singleton.mp hx]
      have sub : mask G (Fᶜ \ I) z⊆{p,q} := by
        intro y hy
        have adj := (mem_inter.mp hy).1; rw [nb] at adj
        exact (mem_union.mp adj).resolve_left (mem_compl.mp (mem_sdiff.mp (mem_inter.mp hy).2).1)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    obtain ⟨cc,cost⟩ := extend_sparse_rows G Fᶜ I (singleton_subset_iff.mpr (mem_compl.mpr zf)) zi c proper narrow
    have one : I.card=1 := card_singleton z
    obtain ⟨cc',cut⟩ := extend_cut G Fᶜ F cc disjoint_compl_left
    rw [union_comm,union_compl] at cut
    have lim := sum_le_sum (s:=F) (fun f hf => show 2*(G.degree f/2)≤6 by have := small f hf; omega)
    rw [sum_const,Nat.nsmul_eq_mul,five] at lim
    exact bad ⟨cc',by omega⟩
  push Not at small
  obtain ⟨f,hf,large⟩ := small
  -- A common vertex of degree eight sees four independent vertices of K.
  -- The remaining vertex u is adjacent to all three nonisolated ones.
  let J := mask G K f
  have jf : J⊆K := inter_subset_right
  have jind : Independent G J := fun x hx y hy => neighbor_independent G sat.prop f x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have fbound (h) (hf : h∈F) : G.degree h≤n K h+4 := by
    have eq : n Z h=G.degree h := by change (G.neighborFinset h∩Z).card=_; rw [inter_eq_left.mpr (fOutside h hf),G.card_neighborFinset_eq_degree]
    have nh := mask_add G h K A ka; rw [splitZ] at nh
    have lim : n A h≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset h) (s₂:=A))).trans_eq four
    change n Z h=n K h+n A h at nh
    omega
  have j4 : 4≤J.card := by have := fbound f hf; change 4≤n K f; omega
  have jnot : J≠K := by
    intro eq
    have ind : Independent G K := eq ▸ jind
    have zero := independent_zero G K ind
    have vol := FiveHighParts.induced_volume G K
    change (∑ x∈K,n K x)=0 at zero
    change (∑ x∈K,n K x)=2*(G.induce (K : Set V)).edgeFinset.card at vol
    change (G.induce (K : Set V)).edgeFinset.card=3 at three
    omega
  have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨jf,jnot⟩)
  have single : (K \ J).card=1 := by rw [card_sdiff_of_subset jf,k5]; omega
  obtain ⟨u,alone⟩ := card_eq_one.mp single
  have ou : u∈K \ J := alone.symm ▸ mem_singleton_self _
  have uk := (mem_sdiff.mp ou).1
  have adjacent {x} (xk : x∈K) (xz : x≠z) (xu : x≠u) : G.Adj x u := by
    have xj : x∈J := by
      by_contra nj
      have e : x∈K \ J := mem_sdiff.mpr ⟨xk,nj⟩
      rw [alone,mem_singleton] at e; exact xu e
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun h => xz (unique x xk h)))
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have yo : y∈K \ J := mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun yj => jind x xj y yj xy⟩
    rw [alone,mem_singleton] at yo; exact yo ▸ xy
  have common := (FivePoint86.common_neighbours G sat order mass cap four bad a b da db five).1 u (mem_sdiff.mp uk).1
  obtain ⟨h,hh⟩ := card_pos.mp common
  have hF := (mem_inter.mp hh).2
  have hu := ((G.mem_neighborFinset _ _).mp (mem_inter.mp hh).1).symm
  have hsub : mask G K h⊆{u,z} := by
    intro x hx
    by_cases xu : x=u
    · exact mem_insert.mpr (Or.inl xu)
    by_cases xz : x=z
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr xz))
    exact (neighbor_independent G sat.prop h x u (mem_inter.mp hx).1 ((G.mem_neighborFinset _ _).mpr hu)
      (adjacent (mem_inter.mp hx).2 xz xu)).elim
  have lowH : G.degree h≤6 := by
    have hn := (card_le_card hsub).trans (card_insert_le u {z})
    rw [card_singleton] at hn; change n K h≤_ at hn
    have := fbound h hF; omega
  -- Add F before z. The special vertex h then costs at most two and the
  -- other four common vertices cost at most three each. Finally z costs three.
  let U := Iᶜ
  have fsub : F⊆U := fun x hx => mem_compl.mpr fun hi => zf (mem_singleton.mp hi ▸ hx)
  have rest : U \ F=Fᶜ \ I := by ext; simp only [U,mem_sdiff,mem_compl]; tauto
  let bnd (x : V) := if x=h then 2 else 3
  have bound (x) (xf : x∈F) : (mask G (U \ F) x).card≤2*bnd x+1 := by
    have zx : x∈G.neighborFinset z := nb ▸ mem_union_left _ xf
    have xz := ((G.mem_neighborFinset _ _).mp zx).symm
    have one : mask G I x={z} := inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr xz))
    have add := mask_add G x U I disjoint_compl_left
    rw [show U∪I=univ by rw [union_comm]; exact union_compl I,one,card_singleton] at add
    have all : (mask G univ x).card=G.degree x := by simp [mask]
    rw [all] at add
    have le := card_le_card (show mask G (U \ F) x⊆mask G U x from
      fun _ hy => mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_sdiff.mp (mem_inter.mp hy).2).1⟩)
    have low : G.degree x≤8 := by
      have ne : G.degree x≠9 := fun eq => (mem_compl.mp (az (mem_filter.mpr ⟨mem_univ _,eq⟩))) (mem_union_left R (mem_inter.mp xf).1)
      have := cap x; omega
    by_cases eq : x=h
    · subst x; simp only [bnd,if_true]; omega
    · simp only [bnd,if_neg eq]; omega
  obtain ⟨cc,cost⟩ := extend_rows G U F fsub fi c (rest.symm ▸ proper) bnd bound
  have suma := sum_erase_add F bnd hF
  have othersCost : (∑ x∈F.erase h,bnd x)=12 := by
    rw [sum_congr rfl (fun x hx => show bnd x=3 by simp [bnd,(mem_erase.mp hx).1]),
      sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hF,five]
  have bh : bnd h=2 := by simp [bnd]
  obtain ⟨cc',cut⟩ := extend_cut G U I cc disjoint_compl_left
  rw [show U∪I=univ by rw [union_comm]; exact union_compl I] at cut
  change lossOn G univ cc'≤lossOn G U cc+∑ x∈{z},2*(G.degree x/2) at cut
  rw [sum_singleton,dz] at cut
  exact bad ⟨cc',by omega⟩

#print axioms four_high_cut

/-- Combining the four-high proof with the previously settled smaller counts. -/
theorem at_most_four (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases h : (univ.filter fun x => G.degree x=9).card≤3
  · exact ThreeHighCut86.at_most_three G sat order mass cap h
  · exact four_high_cut G sat order mass cap (by omega)

#print axioms at_most_four

/-- In the 86-edge stratum with maximum degree at most nine, only five
through seven pairwise nonadjacent degree-nine vertices remain possible. -/
theorem remaining_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    5≤A.card ∧ A.card≤7 ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) := by
  intro A
  have lower : ¬A.card≤4 := fun h => bad (at_most_four G sat order mass cap h)
  obtain ⟨_,upper,ind⟩ := ThreeHighCut86.remaining_counts G sat order mass cap bad
  exact ⟨by omega,upper,ind⟩

#print axioms remaining_counts

end Erdos23AdjacentNine.ThreeIso86
