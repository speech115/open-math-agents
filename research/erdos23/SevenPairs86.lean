import FiveCut86

/-! The seven-high cut at 86 edges and the remaining six-high configurations.
The neighbourhood-type argument follows the 87-edge proof in AdjacentNine.
The pair and residual cut balances below use the edge count 86. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenPairs86
open private Independent mask neighbor_independent independent_zero deficit_identity transfer
  volume_peel mask_add mask_disjoint internal_sum loss_compl_side general_cut shift_into
  no_three_complete_pairs type_color_degree meet_one_side third_set_covers from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem high_budget_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    ∀ a∈A, let S := G.neighborFinset a
           let w := ∑ x∈S, G.degree x
           (∑ x∈Sᶜ, (8-G.degree x))+68=A.card+w := by
  classical
  intro A a ha S w
  let δ (x : V) := 8-G.degree x
  have da (x) : x∈A ↔ G.degree x=9 := by simp [A]
  have ia := (obstruction_profile G ht order cap bad).1
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans ((da a).mp ha)
  have sl (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun eq => ia a ha x ((da x).mpr eq) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have ds := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at ds
  have both := sum_add_sum_compl A δ
  rw [sum_eq_zero (fun x hx => show δ x=0 by simp [δ,(da x).mp hx]),zero_add] at both
  have split := sum_add_sum_compl S δ
  have budget := sum_congr (s₁:=S) rfl (fun x hx => Nat.sub_add_cancel (sl x hx))
  change (∑ x∈S, (δ x+G.degree x))=∑ _∈S, 8 at budget
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at budget
  change (∑ x∈S, δ x)+w=_ at budget
  change (∑ x∈Sᶜ, δ x)+68=A.card+w
  omega


private theorem high_switch_budget_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    ∀ U⊆Sᶜ, Independent G U →
      d+(∑ x∈U, G.degree x)≤A.card+2*(∑ x∈U, (mask G S x).card) := by
  classical
  intro A S d U sub ind
  have isS : Independent G S := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have bal := high_budget_86 G ht order mass cap bad a (mem_filter.mpr ⟨mem_univ _,da⟩)
  change d+68=A.card+(∑ z∈S, G.degree z) at bal
  have e := transfer G S U (disjoint_left.mpr fun z hz hu => mem_compl.mp (sub hu) hz) isS ind
  have no : 34<lossOn G univ (fun x => decide (x∈S∪U)) := by by_contra! h; exact bad ⟨_,h⟩
  omega

/-- In an 86-edge obstruction, all high vertices sharing at most four
neighbors with a fixed high vertex have a joint budget. An intersection
of three costs three units and an intersection of four costs one. -/
theorem high_overlap_budget_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x∩S).card
    let B := A.filter fun x => n x≤4
    (∑ x∈Sᶜ, (8-G.degree x))+(∑ x∈B, (9-2*n x))≤A.card := by
  classical
  intro A S n B
  have ia := (obstruction_profile G ht order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have sub : B⊆A := filter_subset _ _
  have ind : Independent G B := fun x hx y hy => ia x (sub hx) y (sub hy)
  have out : B⊆Sᶜ := fun x hx => mem_compl.mpr fun h => ia a ha x (sub hx) ((G.mem_neighborFinset _ _).mp h)
  have gain := high_switch_budget_86 G ht order mass cap bad a da B out ind
  change (∑ x∈Sᶜ, (8-G.degree x))+(∑ x∈B, G.degree x)≤A.card+2*(∑ x∈B, n x) at gain
  have row (x) (hx : x∈B) : (9-2*n x)+2*n x=G.degree x := by
    have l : n x≤4 := (mem_filter.mp hx).2
    have h : G.degree x=9 := (mem_filter.mp (sub hx)).2; omega
  have tally := sum_congr rfl row
  rw [sum_add_distrib,← mul_sum] at tally
  omega

private theorem high_pair_balance_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let m := (R∩S).card
    let P := S\R
    let Q := R\S
    let W := S∪R
    let e := ∑ x∈Q, (G.neighborFinset x∩P).card
    let D := ∑ x∈Wᶜ, (8-G.degree x)
    0<Q.card ∧ P.card=Q.card ∧ Q.card+m=9 ∧ e≤Q.card*Q.card ∧
      (∑ x∈Sᶜ, (8-G.degree x))+9≤A.card+2*m ∧ 8*Q.card+D≤A.card+2*e ∧
      lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*D=36+2*A.card+4*e := by
  classical
  intro A S R m P Q
  let d := ∑ x∈Sᶜ, (8-G.degree x)
  let e := ∑ x∈Q, (mask G P x).card
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree b).trans db
  have t : Q.card+m=9 := (card_sdiff_add_card_inter R S).trans r9
  have p : P.card+m=9 := by
    have h := card_sdiff_add_card_inter S R; rw [inter_comm S R,s9] at h; exact h
  have pos : 0<Q.card := by
    by_contra! empty
    have sub : R⊆S := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : Q.card=0))
    exact diff (eq_of_subset_of_card_le sub (by omega)).symm
  have ia := (obstruction_profile G ht order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have ob : b∈Sᶜ := mem_compl.mpr fun h => ia a ha b hb ((G.mem_neighborFinset _ _).mp h)
  have one := high_switch_budget_86 G ht order mass cap bad a da {b} (singleton_subset_iff.mpr ob)
    (fun x hx y hy => by rw [mem_singleton.mp hx,mem_singleton.mp hy]; exact G.loopless.irrefl _)
  simp only [sum_singleton,db] at one
  change d+9≤A.card+2*m at one
  have indR : Independent G R := fun x hx y hy => neighbor_independent G ht b x y hx hy
  have sub : Q⊆Sᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have ind : Independent G Q := fun x hx y hy => indR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have row (x) (hx : x∈Q) : (mask G S x).card=(mask G P x).card := by
    congr 1
    ext y
    constructor
    · intro h
      have ys := (mem_inter.mp h).2
      exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_sdiff.mpr ⟨ys,fun yr =>
        indR x (mem_sdiff.mp hx).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩⟩
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩

  let W := S∪R
  let δ (x : V) := 8-G.degree x
  have cut := transfer G S Q (disjoint_left.mpr fun z hs hq => (mem_sdiff.mp hq).2 hs)
    (fun x hx y hy => neighbor_independent G ht a x y hx hy) ind
  have unionEq : S∪Q=W := by ext; simp only [Q,W,mem_union,mem_sdiff]; tauto
  rw [unionEq,sum_congr rfl row,mass] at cut
  have weight := high_budget_86 G ht order mass cap bad a ha
  change d+68=A.card+(∑ x∈S,G.degree x) at weight
  have low (x) (hx : x∈Q) : G.degree x≤8 := by
    have out : x∉A := fun h => ia b hb x h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1)
    have dbound := cap x
    have dne : G.degree x≠9 := fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩)
    omega
  have vol := sum_congr (s₁:=Q) rfl (fun x hx => Nat.sub_add_cancel (low x hx))
  change (∑ x∈Q, (δ x+G.degree x))=∑ _∈Q, 8 at vol
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at vol
  have comp : Sᶜ\Q=Wᶜ := by ext; simp only [Q,W,mem_sdiff,mem_compl,mem_union]; tauto
  have split := sum_sdiff sub (f:=δ)
  rw [comp] at split
  change (∑ x∈Wᶜ,δ x)+(∑ x∈Q,δ x)=d at split
  change lossOn G univ (fun x => decide (x∈W))+2*((∑ x∈S,G.degree x)+∑ x∈Q,G.degree x)=2*86+4*e at cut
  have no : 34<lossOn G univ (fun x => decide (x∈W)) := by by_contra! h; exact bad ⟨_,h⟩
  have top (x) (_ : x∈Q) : (mask G P x).card≤P.card := card_le_card inter_subset_right
  have ceiling := sum_le_sum top
  rw [sum_const,Nat.nsmul_eq_mul,show P.card=Q.card by omega] at ceiling
  change e≤Q.card*Q.card at ceiling
  refine ⟨pos,by omega,t,ceiling,one,?_,?_⟩
  · change 8*Q.card+(∑ x∈Wᶜ,δ x)≤A.card+2*e
    omega
  · change lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*(∑ x∈Wᶜ,δ x)=36+2*A.card+4*e
    omega

private theorem missing_rectangle_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (I : Finset V) (ind : Independent G I) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    (I∩(S\R)).card*(I∩(R\S)).card≤((univ.filter (fun x => G.degree x=9)).card)/2 := by
  classical
  intro S R
  let P := S\R
  let Q := R\S
  let h := (I∩P).card
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree b).trans db
  change (S∩R).card=5 at five
  have ne : S≠R := by intro e; rw [e,inter_self,r9] at five; omega
  have pc : P.card=4 := by have t := card_sdiff_add_card_inter S R; change P.card+_=S.card at t; omega
  have qc : Q.card=4 := by have t := card_sdiff_add_card_inter R S; rw [inter_comm R S] at t; change Q.card+_=R.card at t; omega
  have lower := (high_pair_balance_86 G ht order mass cap bad a b da db ne).2.2.2.2.2.1
  change 8*Q.card+_≤(univ.filter (fun x => G.degree x=9)).card+2*(∑ x∈Q, (mask G P x).card) at lower
  have row (x) (_ : x∈Q) : (mask G P x).card+(if x∈I then h else 0)≤P.card := by
    split
    · rename_i xi
      have dis : Disjoint (mask G P x) (I∩P) := disjoint_left.mpr fun y hy iy =>
        ind x xi y (mem_inter.mp iy).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      have e := card_le_card (show mask G P x ∪ (I∩P) ⊆ P from union_subset inter_subset_right inter_subset_right)
      rwa [card_union_of_disjoint dis] at e
    · simpa using (card_le_card (show mask G P x⊆P from inter_subset_right))
  have e := sum_le_sum row
  have filt : Q.filter (fun x => x∈I)=I∩Q := by ext; simp [and_comm]
  simp only [sum_add_distrib,sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero,filt,pc,qc] at e
  rw [qc] at lower
  change h*(I∩Q).card≤((univ.filter (fun x => G.degree x=9)).card)/2
  rw [mul_comm h]; omega

private structure TripleBudget (h p q r t i j k : ℕ) : Prop where
  hp : 9≤h+2*p ∧ p≤5
  hq : 9≤h+2*q ∧ q≤5
  hr : 9≤h+2*r ∧ r≤5
  small : t≤5
  triple : t≤p ∧ t≤q ∧ t≤r
  hi : 1 ≤ i
  hj : 1 ≤ j
  hk : 1 ≤ k
  cover : 5+h+t≤p+q+r
  xp : p=5 → (q-t)*(r-t)≤h/2
  xq : q=5 → (p-t)*(r-t)≤h/2
  xr : r=5 → (p-t)*(q-t)≤h/2
  cost : (p-t)*(4+k-p)+(q-t)*(4+j-q)+(r-t)*(4+i-r)+t*(13+t-(p+q+r))≤4+h

private theorem bounded_high_triple_budget_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    let t := ((N a∩N b)∩N c).card
    p≤5 → q≤5 → r≤5 → TripleBudget A.card p q r t (C a).card (C b).card (C c).card ∧
      ((N a∪N b)∪N c).card+(p+q+r)=27+t := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r t p5 q5 r5
  let F := (N a∩N b)∩N c
  let D (x y z : V) := (N x∩N y)\N z
  let δ (x : V) := 8-G.degree x
  have deg (z) (hz : z∈A) : G.degree z=9 := (mem_filter.mp hz).2
  have nine (z) (hz : z∈A) : (N z).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg z hz)
  have ia := (obstruction_profile G ht order cap bad).1
  have out (x) (hx : x∈A) (y) (hy : y∈A) : x∉N y := fun h =>
    ia y hy x hx ((G.mem_neighborFinset _ _).mp h)
  have ind (z) : Independent G (N z) := fun x hx y hy => neighbor_independent G ht z x y hx hy
  have pos (z) (hz : z∈A) : 1≤(C z).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have range' (x y) (hx : x∈A) (hy : y∈A) (ne : N x≠N y) :
      9≤A.card+2*(N x∩N y).card := by
    have lo := (high_pair_balance_86 G ht order mass cap bad y x (deg y hy) (deg x hx) ne.symm).2.2.2.2.1
    change _+9≤A.card+2*(N x∩N y).card at lo
    omega
  have hp : 9≤A.card+2*p ∧ p≤5 := ⟨range' a b ha hb ab,p5⟩
  have hq : 9≤A.card+2*q ∧ q≤5 := ⟨range' a c ha hc ac,q5⟩
  have hr : 9≤A.card+2*r ∧ r≤5 := ⟨range' b c hb hc bc,r5⟩
  have tr (x y z : Finset V) : (x∩z)∩y=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have rotate (x y z : Finset V) : (y∩z)∩x=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have sizeD (x y z : V) : (D x y z).card+((N x∩N y)∩N z).card=(N x∩N y).card :=
    card_sdiff_add_card_inter _ _
  have size1 := sizeD a b c; have size2 := sizeD a c b; have size3 := sizeD b c a
  rw [tr] at size2; rw [rotate (N a) (N b) (N c)] at size3
  change (D a b c).card+t=p at size1; change (D a c b).card+t=q at size2; change (D b c a).card+t=r at size3
  have prod (x y z) (hx : x∈A) (hy : y∈A) (m : (N x∩N y).card=5) :
      (D x z y).card*(D y z x).card≤A.card/2 := by
    have e := missing_rectangle_86 G ht order mass cap bad x y (deg x hx) (deg y hy) m (N z) (ind z)
    change ((N z)∩(N x\N y)).card*((N z)∩(N y\N x)).card≤A.card/2 at e
    have eq (u v) : N z∩(N u\N v)=D u z v := by ext; simp only [D,mem_inter,mem_sdiff]; tauto
    rwa [eq,eq] at e
  have flipD (x y z) : D x y z=D y x z := by dsimp [D]; rw [inter_comm]
  have prod1 (h : p=5) : (q-t)*(r-t)≤A.card/2 := by
    have e := prod a b c ha hb h
    rwa [show q-t=(D a c b).card by omega,show r-t=(D b c a).card by omega]
  have prod2 (h : q=5) : (p-t)*(r-t)≤A.card/2 := by
    have e := prod a c b ha hc h; rw [flipD c b a] at e
    rwa [show p-t=(D a b c).card by omega,show r-t=(D b c a).card by omega]
  have prod3 (h : r=5) : (p-t)*(q-t)≤A.card/2 := by
    have e := prod b c a hb hc h; rw [flipD b a c,flipD c a b] at e
    rwa [show p-t=(D a b c).card by omega,show q-t=(D a c b).card by omega]
  have costD (x y z) (hx : x∈A) (hy : y∈A) :
      (D x y z).card*(4+(C z).card-(N x∩N y).card)≤∑ v∈D x y z, δ v := by
    have row (v) (hv : v∈D x y z) : 4+(C z).card-(N x∩N y).card≤δ v := by
      have sub : G.neighborFinset v∪C z ⊆ (N x∪N y)ᶜ := by
        intro w hw; apply mem_compl.mpr; intro h
        rcases mem_union.mp hw with adj|cw
        · exact (mem_union.mp h).elim
            (fun a' => ind x v (mem_inter.mp (mem_sdiff.mp hv).1).1 w a' ((G.mem_neighborFinset _ _).mp adj))
            (fun b' => ind y v (mem_inter.mp (mem_sdiff.mp hv).1).2 w b' ((G.mem_neighborFinset _ _).mp adj))
        · exact (mem_union.mp h).elim (out w (mem_filter.mp cw).1 x hx) (out w (mem_filter.mp cw).1 y hy)
      have di : Disjoint (G.neighborFinset v) (C z) := disjoint_left.mpr fun w adj cw =>
        (mem_sdiff.mp hv).2 ((mem_filter.mp cw).2 ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm)
      have count := card_le_card sub
      rw [card_union_of_disjoint di,G.card_neighborFinset_eq_degree,card_compl,order] at count
      have e := card_union_add_card_inter (N x) (N y); rw [nine x hx,nine y hy] at e
      have sz := card_le_univ (N x∪N y); rw [order] at sz
      dsimp [δ]; omega
    have e := sum_le_sum row; rwa [sum_const,Nat.nsmul_eq_mul] at e
  let W := (N a∪N b)∪N c
  have cardW : W.card+(p+q+r)=27+t := by
    have u := card_union_add_card_inter (N a) (N b)
    have v := card_union_add_card_inter (N a∪N b) (N c)
    have w := card_union_add_card_inter (N a∩N c) (N b∩N c)
    rw [← union_inter_distrib_right] at w
    have eq : (N a∩N c)∩(N b∩N c)=F := by ext; simp only [F,mem_inter]; tauto
    rw [eq] at w
    rw [nine a ha,nine b hb] at u; rw [nine c hc] at v
    change _+p=9+9 at u; change W.card+_= _+9 at v; change _+t=q+r at w; omega
  have costF : t*(13+t-(p+q+r))≤∑ x∈F, δ x := by
    have row (v) (hv : v∈F) : 13+t-(p+q+r)≤δ v := by
      have sub : G.neighborFinset v⊆Wᶜ := by
        intro w hw; apply mem_compl.mpr; intro h
        have adj := (G.mem_neighborFinset _ _).mp hw
        exact (mem_union.mp h).elim (fun ab' => (mem_union.mp ab').elim
          (fun hs => ind a v (mem_inter.mp (mem_inter.mp hv).1).1 w hs adj)
          (fun hs => ind b v (mem_inter.mp (mem_inter.mp hv).1).2 w hs adj))
          (fun hs => ind c v (mem_inter.mp hv).2 w hs adj)
      have e := card_le_card sub
      rw [G.card_neighborFinset_eq_degree,card_compl,order] at e
      have sz := card_le_univ W; rw [order] at sz; dsimp [δ]; omega
    have e := sum_le_sum row; rwa [sum_const,Nat.nsmul_eq_mul] at e
  have d12 : Disjoint (D a b c) (D a c b) := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp k).1).2
  have d3 : Disjoint (D a b c∪D a c b) (D b c a) := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_union.mp h).elim
      (fun u => (mem_sdiff.mp k).2 (mem_inter.mp (mem_sdiff.mp u).1).1) (fun u => (mem_sdiff.mp k).2 (mem_inter.mp (mem_sdiff.mp u).1).1)
  have d4 : Disjoint ((D a b c∪D a c b)∪D b c a) F := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_union.mp h).elim (fun u => (mem_union.mp u).elim
      (fun v => (mem_sdiff.mp v).2 (mem_inter.mp k).2) (fun v => (mem_sdiff.mp v).2 (mem_inter.mp (mem_inter.mp k).1).2))
      (fun v => (mem_sdiff.mp v).2 (mem_inter.mp (mem_inter.mp k).1).1)
  have sum := sum_le_univ_sum_of_nonneg (s:=((D a b c∪D a c b)∪D b c a)∪F) (f:=δ) (fun _ => Nat.zero_le _)
  rw [sum_union d4,sum_union d3,sum_union d12] at sum
  have split := sum_add_sum_compl A δ
  rw [sum_eq_zero (s:=A) (fun z hz => show δ z=0 by simp [δ,deg z hz]),zero_add] at split
  have total := deficit_identity G order cap
  change (∑ x∈Aᶜ, δ x)+2*G.edgeFinset.card=176+A.card at total
  rw [mass,split] at total
  have e1 := costD a b c ha hb; have e2 := costD a c b ha hc; have e3 := costD b c a hb hc
  change (D a b c).card*(4+(C c).card-p)≤_ at e1
  change (D a c b).card*(4+(C b).card-q)≤_ at e2
  change (D b c a).card*(4+(C a).card-r)≤_ at e3
  have sub : W⊆Aᶜ := by
    intro x hx; apply mem_compl.mpr; intro h
    exact (mem_union.mp hx).elim (fun ab' => (mem_union.mp ab').elim (out x h a ha) (out x h b hb)) (out x h c hc)
  have count := card_le_card sub
  rw [card_compl, order] at count
  refine ⟨⟨hp,hq,hr,by omega,by omega,pos a ha,pos b hb,pos c hc,?_,prod1,prod2,prod3,?_⟩,cardW⟩
  · have bound := card_le_univ A
    rw [order] at bound; omega
  · rw [show p-t=(D a b c).card by omega,show q-t=(D a c b).card by omega,show r-t=(D b c a).card by omega]
    omega

private theorem no_seven_small_triple {p q r t i j k : ℕ} (B : TripleBudget 7 p q r t i j k) : False := by
  obtain ⟨⟨_,hp⟩,⟨_,hq⟩,⟨_,hr⟩,_,ts,hi,hj,hk,cover,xp,xq,xr,cost⟩ := B
  have block {u v w : ℕ} (uw : u≤5) (vw : v≤5) (cw : 12+w≤5+u+v) : 4≤(u-w)*(v-w) :=
    Nat.mul_le_mul (show 2≤u-w by omega) (show 2≤v-w by omega)
  have n5p : p≠5 := by intro e; have a := xp e; have b := block hq hr (show 12+t≤5+q+r by omega); omega
  have n5q : q≠5 := by intro e; have a := xq e; have b := block hp hr (show 12+t≤5+p+r by omega); omega
  have n5r : r≠5 := by intro e; have a := xr e; have b := block hp hq (show 12+t≤5+p+q by omega); omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ : p=4 ∧ q=4 ∧ r=4 ∧ t=0 := by omega
  omega

private theorem seven_far_pair_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let close (a b : V) := (N a∩N b).card=6 ∨ (N a∩N b).card=8
    ∀ x∈A, ∀ y∈A, N x≠N y → ¬close x y → (N x∩N y).card≤5 := by
  classical
  intro A N close x hx y hy ne no
  let t := (N x\N y).card
  let m := (N x∩N y).card
  let e := ∑ v∈N x\N y,(G.neighborFinset v∩(N y\N x)).card
  obtain ⟨pos,_,sz,top,_,floor,_⟩ := high_pair_balance_86 G ht order mass cap bad y x
    (mem_filter.mp hy).2 (mem_filter.mp hx).2 ne.symm
  change 0<t at pos; change t+m=9 at sz; change e≤t*t at top
  rw [seven] at floor; change 8*t+_≤7+2*e at floor
  change ¬(m=6 ∨ m=8) at no; change m≤5
  by_contra! big
  have two : t=2 := by omega
  rw [two] at top floor; omega

/-- Every triple of distinct high neighborhoods in a seven-high obstruction
contains two with exactly six or eight common neighbors. -/
theorem seven_high_triple_overlap_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let close (a b : V) := (N a∩N b).card=6 ∨ (N a∩N b).card=8
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c → close a b ∨ close a c ∨ close b c := by
  classical
  intro A N close a ha b hb c hc ab ac bc
  have far (x y) (hx : x∈A) (hy : y∈A) (ne : N x≠N y) := seven_far_pair_86 G ht order mass cap seven bad x hx y hy ne
  by_contra! none
  have B := (bounded_high_triple_budget_86 G ht order mass cap bad a ha b hb c hc ab ac bc
    (far a b ha hb ab none.1) (far a c ha hc ac none.2.1) (far b c hb hc bc none.2.2)).1
  rw [seven] at B
  exact no_seven_small_triple B

/-- The two differences of a close pair form a complete bipartite graph.
Their neighbourhood union loses nineteen edges minus the outside degree
deficit, which is at most one. -/
theorem seven_close_pair_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let W := S∪R
    (∀ x∈S\R, ∀ y∈R\S, G.Adj x y) ∧ (∑ z∈Wᶜ, (8-G.degree z))≤1 ∧
      lossOn G univ (fun x => decide (x∈W))+2*(∑ z∈Wᶜ, (8-G.degree z))=38 := by
  classical
  intro S R W
  let P := S\R
  let Q := R\S
  let m := (R∩S).card
  let e := ∑ y∈Q, (G.neighborFinset y∩P).card
  let d := ∑ z∈Wᶜ,(8-G.degree z)
  have sr : S≠R := by
    intro eq; change (S∩R).card=6 ∨ (S∩R).card=8 at close
    rw [eq,inter_self,show R.card=9 from (G.card_neighborFinset_eq_degree b).trans db] at close
    omega
  obtain ⟨_,equal,t,hi,_,floor,identity⟩ := high_pair_balance_86 G ht order mass cap bad a b da db sr
  rw [seven] at floor identity
  change P.card=Q.card at equal; change Q.card+m=9 at t
  change e≤Q.card*Q.card at hi
  change 8*Q.card+d≤7+2*e at floor
  change lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*d=36+2*7+4*e at identity
  change (S∩R).card=6 ∨ (S∩R).card=8 at close
  rw [inter_comm S R] at close; change m=6 ∨ m=8 at close
  have casesQ : Q.card=3 ∨ Q.card=1 := by omega
  have facts : e=Q.card*Q.card ∧ d≤1 ∧ lossOn G univ (fun x => decide (x∈W))+2*d=38 := by
    rcases casesQ with h|h <;> rw [h] at hi floor identity ⊢ <;> omega
  have total : e=∑ _∈Q,P.card := by rw [sum_const,Nat.nsmul_eq_mul,equal]; exact facts.1
  have rows := (sum_eq_sum_iff_of_le (s:=Q) (f:=fun y => (G.neighborFinset y∩P).card) (g:=fun _ => P.card)
    (fun _ _ => card_le_card inter_subset_right)).mp total
  refine ⟨?_,facts.2⟩
  · intro x hx y hy
    have eq := eq_of_subset_of_card_le (show G.neighborFinset y∩P⊆P from inter_subset_right) (rows y hy).ge
    have inside : x∈G.neighborFinset y∩P := by rw [eq]; exact hx
    exact ((G.mem_neighborFinset y x).mp (mem_inter.mp inside).1).symm

/-- A seven-high obstruction has a close pair of distinct high vertices. -/
theorem seven_nines_close_pair_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ a b, G.degree a=9 ∧ G.degree b=9 ∧
      ((G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let C (a : V) := A.filter fun x => N x=N a
  have size : A.card=7 := seven
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have small (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! big
    have sub : C a ⊆ univ.filter (fun x => N x=N a) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card sub)))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have miss (T : Finset V) (sz : T.card<7) : ∃ b∈A, b∉T := by
    by_contra! all
    have c := card_le_card (show A⊆T from all); omega
  have ca := small a ha
  obtain ⟨b,hb,nb⟩ := miss (C a) (by omega)
  have ab : N a≠N b := fun eq => nb (mem_filter.mpr ⟨hb,eq.symm⟩)
  have csum := card_union_le (C a) (C b)
  have cb := small b hb
  obtain ⟨c,hc,nc⟩ := miss (C a∪C b) (by omega)
  have ac : N a≠N c := fun eq => nc (mem_union_left _ (mem_filter.mpr ⟨hc,eq.symm⟩))
  have bc : N b≠N c := fun eq => nc (mem_union_right _ (mem_filter.mpr ⟨hc,eq.symm⟩))
  obtain h|h|h := seven_high_triple_overlap_86 G ht order mass cap seven bad a ha b hb c hc ab ac bc
  · exact ⟨a,b,deg a ha,deg b hb,h⟩
  · exact ⟨a,c,deg a ha,deg c hc,h⟩
  · exact ⟨b,c,deg b hb,deg c hc,h⟩

/-- Five distinct neighborhoods among the seven high vertices already suffice
for a seventeen-deletion cut. Close pairs and the remaining pairs define a
two-coloring of the neighborhood types with no monochromatic triple. -/
theorem seven_nines_five_types_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (types : 5≤((univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  let T := A.image N
  let close (S R : Finset V) := (S∩R).card=6 ∨ (S∩R).card=8
  let color (S R : Finset V) := decide (close S R)
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have size (a) (ha : a∈A) : (N a).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg a ha)
  have ind (a) : Independent G (N a) := fun x hx y hy => neighbor_independent G ht a x y hx hy
  have mixed : ∀ S∈T, ∀ R∈T, ∀ Z∈T, S≠R → S≠Z → R≠Z → ¬(color S R=color S Z ∧ color S Z=color R Z) := by
    intro S hS R hR Z hZ sr sz rz same
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hR
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hZ
    have someClose := seven_high_triple_overlap_86 G ht order mass cap seven bad a ha b hb c hc sr sz rz
    change close (N a) (N b) ∨ close (N a) (N c) ∨ close (N b) (N c) at someClose
    have someTrue : color (N a) (N b)=true ∨ color (N a) (N c)=true ∨ color (N b) (N c)=true := by simpa [color] using someClose
    have ab : color (N a) (N b)=true := by rcases someTrue with ab|ac|bc; exact ab; exact same.1.trans ac; exact same.1.trans (same.2.trans bc)
    have ac := same.1.symm.trans ab; have bc := same.2.symm.trans ac
    have link (x y) (hx : x∈A) (hy : y∈A) (yes : color (N x) (N y)=true) :=
      (seven_close_pair_cut_86 G ht order mass cap seven bad x y (deg x hx) (deg y hy) (of_decide_eq_true yes)).1
    exact no_three_complete_pairs G ht (N a) (N b) (N c) sr sz rz (size a ha) (size b hb) (size c hc)
      (ind a) (ind b) (ind c) (link a b ha hb ab) (link a c ha hc ac) (link b c hb hc bc)
  change 5≤T.card at types
  let H (S : Finset V) := (T.erase S).filter (fun Z => color S Z=true)
  have degreeBound (S) (hs : S∈T) : (H S).card≤2 := type_color_degree T color mixed S hs true
  have far (S R) (hs : S∈T) (hr : R∈T) (sr : S≠R) (nc : ¬close S R) : (S∩R).card≤5 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    exact seven_far_pair_86 G ht order mass cap seven bad a ha b hb sr nc
  have card9 (S) (hs : S∈T) : S.card=9 := by obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; exact size a ha
  have low (S) (hs : S∈T) : S⊆Aᶜ := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact fun x hx => mem_compl.mpr fun h => (obstruction_profile G ht order cap bad).1 a ha x h ((G.mem_neighborFinset _ _).mp hx)
  have addH (S Z) (hz : Z∈T) (ne : Z≠S) (linked : close S Z) : Z∈H S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hz⟩,decide_eq_true linked⟩
  -- Two eight-overlap neighbors of S would overlap one another in at least seven.
  have sixPair : ∃ S∈T, ∃ R∈T, S≠R ∧ (S∩R).card=6 := by
    obtain ⟨S,hs⟩ := card_pos.mp (show 0<T.card by omega)
    have two : 1<(H S).card := by
      have bound := type_color_degree T color mixed S hs false
      have split := card_filter_add_card_filter_not (s:=T.erase S) (p:=fun x => color S x=true)
      have eq : (T.erase S).filter (fun x => ¬color S x=true)=(T.erase S).filter (fun x => color S x=false) := by
        ext x; cases e : color S x <;> simp [e]
      rw [eq,card_erase_of_mem hs] at split
      change 1<((T.erase S).filter (fun x => color S x=true)).card
      omega
    obtain ⟨R,hR,Z,hZ,rz⟩ := one_lt_card.mp two
    obtain ⟨re,cr⟩ := mem_filter.mp hR; obtain ⟨ze,cz⟩ := mem_filter.mp hZ
    obtain ⟨rs,hr⟩ := mem_erase.mp re; obtain ⟨zs,hz⟩ := mem_erase.mp ze
    rcases (of_decide_eq_true cr : close S R) with sixR|eightR
    · exact ⟨S,hs,R,hr,rs.symm,sixR⟩
    rcases (of_decide_eq_true cz : close S Z) with sixZ|eightZ
    · exact ⟨S,hs,Z,hz,zs.symm,sixZ⟩
    have notRZ : ¬close R Z := fun yes => mixed S hs R hr Z hz rs.symm zs.symm rz
      ⟨cr.trans cz.symm,cz.trans (decide_eq_true yes).symm⟩
    have five := far R Z hr hz rz notRZ
    have tally := card_union_add_card_inter (S∩R) (S∩Z)
    have union := card_le_card (show (S∩R)∪(S∩Z)⊆S from union_subset inter_subset_left inter_subset_left)
    have common := card_le_card (show (S∩R)∩(S∩Z)⊆R∩Z from fun x h =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp (mem_inter.mp h).2).2⟩)
    rw [card9 S hs] at union; rw [eightR,eightZ] at tally; omega
  obtain ⟨S,hs,R,hr,sr,six⟩ := sixPair
  have comp (Z) (hz : Z∈T) (zs : Z≠S) (zr : Z≠R) : close S Z ∨ close R Z := by
    by_contra! none
    have sz := far S Z hs hz zs.symm none.1; have rz := far R Z hr hz zr.symm none.2
    let W := S∪R
    have union := card_union_add_card_inter S R; rw [card9 S hs,card9 R hr,six] at union
    have twelve : W.card=12 := by dsimp [W]; omega
    have sub : W⊆Aᶜ := union_subset (low S hs) (low R hr)
    have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
    have out := card_le_card (show Z\W⊆Aᶜ\W from fun x hx => mem_sdiff.mpr ⟨low Z hz (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
    rw [card_sdiff_of_subset sub,l15,twelve] at out
    have meet := card_sdiff_add_card_inter Z W; rw [card9 Z hz] at meet
    have many : 6≤(Z∩W).card := by omega
    have off (Y : Finset V) (small : (Y∩Z).card≤5) : ∃ x∈Z∩W, x∉Y := by
      by_contra! incl
      have bound := card_le_card (show Z∩W⊆Y∩Z from fun x hx => mem_inter.mpr ⟨incl x hx,(mem_inter.mp hx).1⟩)
      omega
    obtain ⟨u,hu,ur⟩ := off R rz; obtain ⟨v,hv,vs⟩ := off S sz
    have up : u∈S\R := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hu).2).resolve_right ur,ur⟩
    have vq : v∈R\S := mem_sdiff.mpr ⟨(mem_union.mp (mem_inter.mp hv).2).resolve_left vs,vs⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr; obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have link := (seven_close_pair_cut_86 G ht order mass cap seven bad a b (deg a ha) (deg b hb) (Or.inl six)).1
    exact ind c u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 (link u up v vq)
  have cover : T⊆H S∪H R := by
    intro Z hz
    by_cases zs : Z=S
    · subst Z; apply mem_union_right; apply addH R S hs sr
      left; rwa [inter_comm]
    by_cases zr : Z=R
    · subst Z; exact mem_union_left _ (addH S R hr sr.symm (Or.inl six))
    exact (comp Z hz zs zr).elim (fun h => mem_union_left _ (addH S Z hz zs h)) (fun h => mem_union_right _ (addH R Z hz zr h))
  have n := (card_le_card cover).trans (card_union_le (H S) (H R))
  have l := degreeBound S hs; have r := degreeBound R hr; omega


private theorem seven_pair_at_most_six (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (ne : G.neighborFinset a≠G.neighborFinset b)
    (no8 : (G.neighborFinset a∩G.neighborFinset b).card≠8) :
    (G.neighborFinset a∩G.neighborFinset b).card≤6 := by
  by_cases six : (G.neighborFinset a∩G.neighborFinset b).card=6
  · omega
  have h := seven_far_pair_86 G ht order mass cap seven bad a (mem_filter.mpr ⟨mem_univ _,da⟩)
    b (mem_filter.mpr ⟨mem_univ _,db⟩) ne (fun p => p.elim six no8)
  exact h.trans (by decide)

/-- If none of three distinct degree-nine neighborhoods overlaps another in eight
vertices, their union covers all fifteen low vertices of a seven-high obstruction. -/
theorem seven_nines_triple_cover_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
      (N a∩N b).card≠8 → (N a∩N c).card≠8 → (N b∩N c).card≠8 → N a∪N b∪N c=Aᶜ := by
  classical
  intro A N a ha b hb c hc ab ac bc eab eac ebc
  have deg (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have size (x) (hx : x∈A) : (N x).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg x hx)
  have low (x) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h =>
    (obstruction_profile G ht order cap bad).1 x hx y h ((G.mem_neighborFinset x y).mp hy)
  have small (x y) (hx : x∈A) (hy : y∈A) := seven_pair_at_most_six G ht order mass cap seven bad x y (deg x hx) (deg y hy)
  have sab := small a b ha hb ab eab; have sac := small a c ha hc ac eac; have sbc := small b c hb hc bc ebc
  have cover (x y z) (hx : x∈A) (hy : y∈A) (hz : z∈A) (xy : (N x∩N y).card=6)
      (xz : (N x∩N z).card≤6) (yz : (N y∩N z).card≤6) : N x∪N y∪N z=Aᶜ :=
    third_set_covers G _ _ _ _ (low x hx) (low y hy) (low z hz) (by rw [card_compl,order,show A.card=7 from seven])
      (size x hx) (size y hy) (size z hz) xy xz yz
      (fun u hu v hv => neighbor_independent G ht z u v hu hv)
      (seven_close_pair_cut_86 G ht order mass cap seven bad x y (deg x hx) (deg y hy) (Or.inl xy)).1
  rcases seven_high_triple_overlap_86 G ht order mass cap seven bad a ha b hb c hc ab ac bc with ab'|ac'|bc'
  · exact cover a b c ha hb hc (ab'.resolve_right eab) sac sbc
  · have h := cover a c b ha hc hb (ac'.resolve_right eac) sab (by simpa [N,inter_comm] using sbc)
    rwa [union_right_comm] at h
  · have h := cover b c a hb hc ha (bc'.resolve_right ebc)
      (by simpa [N,inter_comm] using sab) (by simpa [N,inter_comm] using sac)
    simpa only [union_assoc,union_left_comm,union_comm] using h

/-- In every seven-high obstruction some low vertex has at least four low
neighbors. Each of its distinct degree-nine neighborhood types therefore
overlaps any other one containing it in exactly eight vertices. -/
theorem seven_nines_low_vertex_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∃ v∈Aᶜ, 4≤(N v∩Aᶜ).card ∧
      ∀ a∈A, ∀ b∈A, v∈N a → v∈N b → N a≠N b → (N a∩N b).card=8 := by
  classical
  intro A N
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have isA := (obstruction_profile G ht order cap bad).1
  have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
  have vol := volume_peel G Aᶜ A disjoint_compl_left
  rw [show Aᶜ∪A=univ by rw [union_comm,union_compl],independent_zero G A isA] at vol
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol
  rw [sum_congr rfl deg,sum_const,show A.card=7 from seven,Nat.nsmul_eq_mul] at vol
  have heavy : ∃ v∈Aᶜ, 4≤(N v∩Aᶜ).card := by
    by_contra! small
    have h := sum_le_sum (s:=Aᶜ) (fun x hx => show (N x∩Aᶜ).card≤3 by have := small x hx; omega)
    rw [sum_const,l15,Nat.nsmul_eq_mul] at h
    change 2*86+0=(∑ x∈Aᶜ,(N x∩Aᶜ).card)+2*(7*9) at vol
    omega
  obtain ⟨v,hv,h4⟩ := heavy
  refine ⟨v,hv,h4,?_⟩
  intro a ha b hb va vb ne
  by_contra eight
  have small := seven_pair_at_most_six G ht order mass cap seven bad a b (deg a ha) (deg b hb) ne eight
  have low (x) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h => isA x hx y h ((G.mem_neighborFinset _ _).mp hy)
  have avoid (x) (hx : v∈N x) : Disjoint (N v∩Aᶜ) (N x) := disjoint_left.mpr fun y hy h =>
    neighbor_independent G ht x v y hx h ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have sep : Disjoint (N v∩Aᶜ) (N a∪N b) := Finset.disjoint_union_right.mpr ⟨avoid a va,avoid b vb⟩
  have bound := card_le_card (union_subset (show N v∩Aᶜ⊆Aᶜ from inter_subset_right) (union_subset (low a ha) (low b hb)))
  rw [card_union_of_disjoint sep,l15] at bound
  have p := card_union_add_card_inter (N a) (N b)
  change (N a∩N b).card≤6 at small
  have ca : (N a).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg a ha)
  have cb : (N b).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg b hb)
  omega

/-- Four distinct high neighborhoods with no pair overlapping in eight are
sufficient for the seventeen-deletion cut, even in the presence of further types. -/
theorem seven_nines_four_types_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (family : Finset (Finset V)) (four : 4≤family.card)
    (high : family⊆(univ.filter (fun x => G.degree x=9)).image (fun x => G.neighborFinset x))
    (no8 : ∀ S∈family, ∀ R∈family, S≠R → (S∩R).card≠8) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨v,hv,_,tight⟩ := seven_nines_low_vertex_86 G ht order mass cap seven bad
  let C := family.filter fun S => v∈S
  have one : C.card≤1 := by
    by_contra! big
    obtain ⟨S,hs,R,hr,sr⟩ := one_lt_card.mp big
    obtain ⟨fs,vs⟩ := mem_filter.mp hs; obtain ⟨fr,vr⟩ := mem_filter.mp hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (high fs); obtain ⟨b,hb,rfl⟩ := mem_image.mp (high fr)
    exact no8 _ fs _ fr sr (tight a ha b hb vs vr sr)
  have sz := card_sdiff_of_subset (show C⊆family from filter_subset _ _)
  obtain ⟨S,hs,R,hr,Z,hz,sr,sz',rz⟩ := two_lt_card.mp (show 2<(family\C).card by omega)
  have info (Y) (hy : Y∈family\C) : Y∈family ∧ v∉Y := by
    obtain ⟨fy,cy⟩ := mem_sdiff.mp hy
    exact ⟨fy,fun h => cy (mem_filter.mpr ⟨fy,h⟩)⟩
  obtain ⟨fs,vs⟩ := info S hs; obtain ⟨fr,vr⟩ := info R hr; obtain ⟨fz,vz⟩ := info Z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (high fs); obtain ⟨b,hb,rfl⟩ := mem_image.mp (high fr)
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (high fz)
  have cov := seven_nines_triple_cover_86 G ht order mass cap seven bad a ha b hb c hc sr sz' rz
    (no8 _ fs _ fr sr) (no8 _ fs _ fz sz') (no8 _ fr _ fz rz)
  have inside := cov.ge hv
  exact (mem_union.mp inside).elim (fun h => (mem_union.mp h).elim vs vr) vz


private theorem seven_path_impossible (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∀ a∈A, ∀ b∈A, ∀ c∈A, (N a∩N b).card=6 → (N c∩N b).card=6 →
      N a∪N b∪N c=Aᶜ → (∀ i∈A, N i=N a ∨ N i=N b ∨ N i=N c) → False := by
  classical
  intro A N a ha b hb c hc ab cb covers types
  let X := N a
  let Z := N b
  let Y := N c
  let P := Aᶜ\(Y∪Z)
  let Q := Aᶜ\(X∪Z)
  let C := A.filter fun i => N i=X
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have nine (i) (hi : i∈A) : (N i).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg i hi)
  have l15 : Aᶜ.card=15 := by rw [card_compl,order,show A.card=7 from seven]
  have ia : Independent G A := (obstruction_profile G ht order cap bad).1
  have low (i) (hi : i∈A) : N i⊆Aᶜ := fun j hj => mem_compl.mpr fun h => ia i hi j h ((G.mem_neighborFinset _ _).mp hj)
  have ix : Independent G X := fun u hu v hv => neighbor_independent G ht a u v hu hv
  have cutY := seven_close_pair_cut_86 G ht order mass cap seven bad c b (deg c hc) (deg b hb) (Or.inl cb)
  have cutX := seven_close_pair_cut_86 G ht order mass cap seven bad a b (deg a ha) (deg b hb) (Or.inl ab)
  change X∪Z∪Y=Aᶜ at covers
  have pX : P⊆X := by
    intro w hw; obtain ⟨hl,off⟩ := mem_sdiff.mp hw
    have h := covers.ge hl
    simp only [mem_union] at h off
    tauto
  have qY : Q⊆Y := by
    intro w hw; obtain ⟨hl,off⟩ := mem_sdiff.mp hw
    exact (mem_union.mp (covers.ge hl)).resolve_left off
  have p3 : P.card=3 := by
    have n := card_union_add_card_inter Y Z
    rw [show Y.card=9 from nine c hc,show Z.card=9 from nine b hb,cb] at n
    have twelve : (Y∪Z).card=12 := by omega
    change (Aᶜ\(Y∪Z)).card=3
    rw [card_sdiff_of_subset (show Y∪Z⊆Aᶜ from union_subset (low c hc) (low b hb)),l15,twelve]
  let defect := ∑ z∈(Y∪Z)ᶜ,(8-G.degree z)
  have bound : defect≤1 := cutY.2.1
  have p8 (u) (hu : u∈P) : 7≤G.degree u ∧ G.degree u≤8 := by
    have h : 8-G.degree u≤defect := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) (mem_compl.mpr (mem_sdiff.mp hu).2)
    have notnine : G.degree u≠9 := fun e => mem_compl.mp (mem_sdiff.mp hu).1 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have limit := cap u
    omega
  have strength : 23≤∑ u∈P,G.degree u := by
    have sub : P⊆(Y∪Z)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have small := sum_le_sum_of_subset (f:=fun u => 8-G.degree u) sub
    change _≤defect at small
    have eq := sum_congr (s₁:=P) rfl (fun u hu => Nat.sub_add_cancel (p8 u hu).2)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,p3] at eq
    omega
  have strength' : (∑ u∈P,G.degree u)≤24 := by
    simpa only [sum_const,Nat.nsmul_eq_mul,p3] using sum_le_sum (fun u hu => (p8 u hu).2)
  have neighbors (u) (hu : u∈P) : mask G A u=C := by
    ext i
    constructor
    · intro h
      obtain ⟨adj,hi⟩ := mem_inter.mp h
      have ui := (G.mem_neighborFinset i u).mpr ((G.mem_neighborFinset _ _).mp adj).symm
      refine mem_filter.mpr ⟨hi,?_⟩
      rcases types i hi with e|e|e
      · exact e
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_right _ (show u∈N b from e ▸ ui)))
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_left _ (show u∈N c from e ▸ ui)))
    · intro h
      obtain ⟨hi,e⟩ := mem_filter.mp h
      have ui : u∈N i := e ▸ pX hu
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset i u).mp ui).symm,hi⟩
  have c3 : C.card=3 := by
    have ap : Disjoint A P := disjoint_left.mpr (fun _ h hp => mem_compl.mp (mem_sdiff.mp hp).1 h)
    have tr := transfer G A P ap ia (fun u hu v hv => ix u (pX hu) v (pX hv))
    have outside : A∪P=(Y∪Z)ᶜ := by
      ext w
      have notA (hw : w∈A) : w∉Y∪Z := fun h => mem_compl.mp (union_subset (low c hc) (low b hb) h) hw
      simp only [P,mem_union,mem_compl,mem_sdiff] at *
      tauto
    rw [outside,loss_compl_side,sum_congr rfl deg,sum_congr rfl (fun u hu => congrArg card (neighbors u hu)),
      sum_const,sum_const,show A.card=7 from seven,p3,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mass] at tr
    have cost := cutY.2.2
    change lossOn G univ (fun w => decide (w∈Y∪Z))+2*defect=38 at cost
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<P.card by omega)
  have edge : ∃ v∈Q, G.Adj u v := by
    by_contra! none
    have sub : mask G Aᶜ u⊆Z\X := by
      intro w hw
      obtain ⟨uw,wl⟩ := mem_inter.mp hw
      have adj := (G.mem_neighborFinset _ _).mp uw
      have wx : w∉X := fun h => ix u (pX hu) w h adj
      refine mem_sdiff.mpr ⟨?_,wx⟩
      by_contra wz
      exact none w (mem_sdiff.mpr ⟨wl,fun h => (mem_union.mp h).elim wx wz⟩) adj
    have bound := card_le_card sub
    have diff := card_sdiff_add_card_inter Z X
    rw [inter_comm Z X,ab,show Z.card=9 from nine b hb] at diff
    have split := mask_add G u A Aᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ u).card=G.degree u by simp [mask],neighbors u hu,c3] at split
    have := p8 u hu
    omega
  obtain ⟨v,hv,uv⟩ := edge
  have full : X∪Y=Aᶜ := by
    apply Subset.antisymm (union_subset (low a ha) (low c hc))
    intro w hw
    by_contra off
    have wx : w∉X := fun e => off (mem_union_left _ e)
    have wy : w∉Y := fun e => off (mem_union_right _ e)
    have wz := (mem_union.mp ((mem_union.mp (covers.ge hw)).resolve_right wy)).resolve_left wx
    have uw := cutX.1 u (mem_sdiff.mpr ⟨pX hu,fun e => (mem_sdiff.mp hu).2 (mem_union_right _ e)⟩)
      w (mem_sdiff.mpr ⟨wz,wx⟩)
    have vw := cutY.1 v (mem_sdiff.mpr ⟨qY hv,fun e => (mem_sdiff.mp hv).2 (mem_union_right _ e)⟩)
      w (mem_sdiff.mpr ⟨wz,wy⟩)
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
  have t := card_union_add_card_inter X Y
  rw [full,l15,show X.card=9 from nine a ha,show Y.card=9 from nine c hc] at t
  have m : (X∩Y).card=3 := by omega
  let B := A.filter fun i => (N i∩Y).card≤4
  have sub : C⊆B := by
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,by rw [e,m]; decide⟩
  let f (i : V) := 9-2*(N i∩Y).card
  have gain := sum_le_sum_of_subset (f:=f) sub
  have val (i) (hi : i∈C) : f i=3 := by simp [f,(mem_filter.mp hi).2,m]
  rw [sum_congr rfl val,sum_const,c3,Nat.nsmul_eq_mul] at gain
  have bound := high_overlap_budget_86 G ht order mass cap bad c (deg c hc)
  change _+(∑ i∈B,f i)≤A.card at bound
  change A.card=7 at seven
  omega

/-- With seven vertices of degree nine, a counterexample at 86 edges must have
two open neighborhoods meeting in eight vertices. -/
theorem seven_nines_no_eight_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7)
    (no8 : ∀ a b, G.degree a=9 → G.degree b=9 → (G.neighborFinset a∩G.neighborFinset b).card≠8) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let A := univ.filter fun x => G.degree x=9
  let T := A.image N
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have not8 (x y) (hx : x∈A) (hy : y∈A) := no8 x y (deg x hx) (deg y hy)
  by_cases four : 4≤T.card
  · apply bad (seven_nines_four_types_cut_86 G ht order mass cap seven T four Subset.rfl ?_)
    intro S hs R hr _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs; obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact not8 x y hx hy
  obtain ⟨a,b,da,db,pair⟩ := seven_nines_close_pair_86 G ht order mass cap seven bad
  have ab : (N a∩N b).card=6 := pair.resolve_right (no8 a b da db)
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have size (i) (hi : i∈A) : (N i).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg i hi)
  have ab' : N a≠N b := by intro e; rw [e,inter_self,size b hb] at ab; contradiction
  let C (i : V) := A.filter fun x => N x=N i
  have small (i) (hi : i∈A) : (C i).card≤3 := by
    by_contra! big
    have sub : C i⊆univ.filter (fun x => N x=N i) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) i (deg i hi) (big.trans_le (card_le_card sub)))
  have third : ∃ c∈A, N c≠N a ∧ N c≠N b := by
    by_contra! no
    have sub : A⊆C a∪C b := by
      intro i hi
      by_cases eq : N i=N a
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,eq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,no i hi eq⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have sa := small a ha; have sb := small b hb
    change A.card=7 at seven; omega
  obtain ⟨c,hc,ca,cb⟩ := third
  have cov := seven_nines_triple_cover_86 G ht order mass cap seven bad a ha b hb c hc ab' ca.symm cb.symm
    (not8 a b ha hb) (not8 a c ha hc) (not8 b c hb hc)
  change N a∪N b∪N c=Aᶜ at cov
  let U : Finset (Finset V) := {N a,N b,N c}
  have exactT : U=T := by
    have hna : N a∉({N b,N c}:Finset (Finset V)) := by simp [ab',ca.symm]
    have three : U.card=3 := by simp [U,hna,cb.symm]
    have memT (i) (hi : i∈A) : N i∈T := mem_image_of_mem _ hi
    exact eq_of_subset_of_card_le (insert_subset (memT a ha) (insert_subset (memT b hb) (singleton_subset_iff.mpr (memT c hc)))) (by omega)
  have types (i) (hi : i∈A) : N i=N a ∨ N i=N b ∨ N i=N c := by
    have mem : N i∈U := exactT.ge (mem_image_of_mem _ hi)
    simpa [U] using mem
  let W := N a∪N b
  have twelve : W.card=12 := by
    have k := card_union_add_card_inter (N a) (N b)
    rw [size a ha,size b hb,ab] at k; change (N a∪N b).card=12; omega
  have count := card_union_add_card_inter W (N c)
  rw [show W∪N c=Aᶜ from cov,card_compl,order,show A.card=7 from seven,twelve,size c hc] at count
  have meet : (N c∩W).card=6 := by rw [inter_comm]; omega
  have link := (seven_close_pair_cut_86 G ht order mass cap seven bad a b da db (Or.inl ab)).1
  have side := meet_one_side G (N a) (N b) (N c) (fun x hx y hy => neighbor_independent G ht c x y hx hy) link
  have six (i) (hi : i∈A) (ci : N c≠N i) (incl : N c∩W⊆N i) : (N c∩N i).card=6 := by
    have sub : N c∩W⊆N c∩N i := fun x h => mem_inter.mpr ⟨(mem_inter.mp h).1,incl h⟩
    have lo := card_le_card sub
    have up := seven_pair_at_most_six G ht order mass cap seven bad c i (deg c hc) (deg i hi) ci (not8 c i hc hi)
    change (N c∩N i).card≤6 at up; omega
  rcases side with s|r
  · apply seven_path_impossible G ht order mass cap seven bad b hb a ha c hc (by simpa [inter_comm] using ab) (six a ha ca s)
    · simpa only [union_assoc,union_left_comm,union_comm,N] using cov
    · intro i hi; simpa only [or_left_comm,or_comm,or_assoc,N] using types i hi
  · exact seven_path_impossible G ht order mass cap seven bad a ha b hb c hc ab (six b hb cb r) cov types


private theorem eight_residual_budget (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (eight : (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    4≤(A.filter (fun i => ¬G.neighborFinset i⊆W)).card ∧
    let K := Aᶜ\W
    K.card=5 ∧ 15≤(∑ i∈A,(mask G K i).card) ∧ ∀ k∈K,(mask G A k).card≤4 := by
  classical
  intro A W
  let K := Aᶜ\W
  let outside := A.filter fun i => ¬G.neighborFinset i⊆W
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have ia := (obstruction_profile G ht order cap bad).1
  have low (i) (di : G.degree i=9) : G.neighborFinset i⊆Aᶜ := fun x hx => mem_compl.mpr fun h =>
    ia i (mem_filter.mpr ⟨mem_univ _,di⟩) x h ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (low a da) (low b db)
  have ten : W.card=10 := by
    have h := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db,eight] at h
    dsimp [W]; omega
  have k5 : K.card=5 := by
    change (Aᶜ\W).card=5
    rw [card_sdiff_of_subset wl,card_compl,order,show A.card=7 from seven,ten]
  have parts : Wᶜ=A∪K := by
    ext x
    have off (h : x∈A) : x∉W := fun m => mem_compl.mp (wl m) h
    simp only [K,mem_sdiff,mem_union,mem_compl]; tauto
  have dis : Disjoint A K := disjoint_left.mpr (fun _ ha hk => mem_compl.mp (mem_sdiff.mp hk).1 ha)
  have close := seven_close_pair_cut_86 G ht order mass cap seven bad a b da db (Or.inr eight)
  let D := ∑ z∈Wᶜ, (8-G.degree z)
  let cost := lossOn G univ (fun x => decide (x∈W))
  have outsideDef : D≤1 := close.2.1
  have balance : cost+2*D=38 := close.2.2
  let n (x : V) := (mask G W x).card
  have tally := general_cut G Wᶜ
  rw [loss_compl_side,mass] at tally
  simp only [sdiff_eq_inter_compl,compl_compl] at tally
  change cost+2*(∑ x∈Wᶜ,n x)=2*86 at tally
  rw [parts,sum_union dis] at tally
  have single (x : V) (ox : x∉W) : G.degree x+D≤2*n x+1 := by
    have disj : Disjoint W {x} := disjoint_left.mpr fun _ h one => ox (mem_singleton.mp one ▸ h)
    have ind : Independent G {x} := fun i hi j hj => by
      rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
    have shift := shift_into G W {x} disj ind
    simp only [sum_singleton] at shift
    change lossOn G univ (fun i => decide (i∈W∪{x}))+2*G.degree x=cost+4*n x at shift
    have lower : 34<lossOn G univ (fun i => decide (i∈W∪{x})) := by
      by_contra! h; exact bad ⟨_,h⟩
    omega
  have low4 (x) (hx : x∈K) : 4≤n x := by
    have ox := (mem_sdiff.mp hx).2
    have defx : 8-G.degree x≤D := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) (mem_compl.mpr ox)
    have gain := single x ox
    omega
  have lows := sum_le_sum low4
  rw [sum_const,k5,Nat.nsmul_eq_mul] at lows
  have sub : outside⊆A := filter_subset _ _
  have highCost (x) (hx : x∈outside) : 4+D≤n x := by
    have high := deg x (sub hx)
    have h := single x (show x∉W from fun h => mem_compl.mp (wl h) (sub hx))
    omega
  have insideCost (x) (hx : x∈A\outside) : n x=9 := by
    have xa := (mem_sdiff.mp hx).1
    have incl : G.neighborFinset x⊆W := by by_contra no; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨xa,no⟩)
    change (G.neighborFinset x∩W).card=9
    rw [inter_eq_left.mpr incl,G.card_neighborFinset_eq_degree,deg x xa]
  have hCost := sum_le_sum highCost
  rw [sum_const,Nat.nsmul_eq_mul] at hCost
  have split := sum_sdiff sub (f:=n)
  rw [sum_congr rfl insideCost,sum_const,card_sdiff_of_subset sub,show A.card=7 from seven,Nat.nsmul_eq_mul] at split
  have many : 4≤outside.card := by
    rcases (show D=0 ∨ D=1 by omega) with h|h <;> rw [h] at hCost <;> omega
  refine ⟨many,k5,?_,?_⟩
  · have cover : W∪K=Aᶜ := union_sdiff_of_subset wl
    have dw : Disjoint W K := disjoint_left.mpr (fun _ hw hk => (mem_sdiff.mp hk).2 hw)
    have row (i) (hi : i∈A) : n i+(mask G K i).card=9 := by
      have sum := mask_add G i W K dw
      rw [cover,show mask G Aᶜ i=G.neighborFinset i from inter_eq_left.mpr (low i (deg i hi)),
        G.card_neighborFinset_eq_degree,deg i hi] at sum
      exact sum.symm
    have sum := sum_congr (s₁:=A) rfl row
    rw [sum_add_distrib,sum_const,show A.card=7 from seven,Nat.nsmul_eq_mul] at sum
    change 15≤∑ i∈A,(mask G K i).card; omega
  · intro k hk
    have upper := cap k
    have lo := low4 k hk
    have sum := mask_add G k W Wᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ k).card=G.degree k by simp [mask]] at sum
    have sub : A⊆Wᶜ := fun i hi => mem_compl.mpr fun h => mem_compl.mp (wl h) hi
    have bound := card_le_card (show mask G A k⊆mask G Wᶜ k from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)
    have notnine : G.degree k≠9 := fun h => mem_compl.mp (mem_sdiff.mp hk).1 (mem_filter.mpr ⟨mem_univ _,h⟩)
    change 4≤(mask G W k).card at lo; omega

/-- At an overlap-eight pair, at least four of the seven high vertices
have a neighbor beyond the union of the two neighborhoods. -/
theorem seven_nines_eight_outside_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (eight : (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    4≤(A.filter (fun i => ¬G.neighborFinset i⊆W)).card :=
  (eight_residual_budget G ht order mass cap seven bad a b da db eight).1

/-- A possible seven-high obstruction now has exactly four distinct
neighborhoods. In particular the target holds for every three-type graph. -/
theorem seven_nines_exactly_four_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    (A.image (fun i => G.neighborFinset i)).card=4 ∧
      ∃ a∈A, ∃ b∈A, (G.neighborFinset a∩G.neighborFinset b).card=8 := by
  classical
  intro A
  let N (i : V) := G.neighborFinset i
  let T := A.image N
  have exists8 : ∃ a b, G.degree a=9 ∧ G.degree b=9 ∧ (N a∩N b).card=8 := by
    by_contra! no
    exact bad (seven_nines_no_eight_cut_86 G ht order mass cap seven no)
  obtain ⟨a,b,da,db,eight⟩ := exists8
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  refine ⟨?_,a,ha,b,hb,eight⟩
  have up : T.card≤4 := by
    by_contra! h
    exact bad (seven_nines_five_types_cut_86 G ht order mass cap seven h)
  let W := N a∪N b
  let D := A.filter fun i => ¬N i⊆W
  have many : 4≤D.card := seven_nines_eight_outside_86 G ht order mass cap seven bad a b da db eight
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<D.card by omega)
  let F := univ.filter fun i => N i=N c
  have few : F.card≤3 := by
    by_contra! h
    exact bad (four_common_nines_cut G ht order (by omega) c (mem_filter.mp (mem_filter.mp hc).1).2 h)
  have diff : ∃ e∈D, N e≠N c := by
    by_contra! all
    have bound := card_le_card (show D⊆F from fun i hi => mem_filter.mpr ⟨mem_univ _,all i hi⟩)
    omega
  obtain ⟨e,he,ec⟩ := diff
  have neq (i) (hi : i∈D) : N i≠N a ∧ N i≠N b := by
    have no := (mem_filter.mp hi).2
    exact ⟨fun h => no (h ▸ subset_union_left),fun h => no (h ▸ subset_union_right)⟩
  have ab : N a≠N b := by
    intro h; rw [h,inter_self,show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db] at eight
    contradiction
  let U : Finset (Finset V) := {N e,N c,N a,N b}
  have four : U.card=4 := by
    simp [U,ec,(neq e he).1,(neq e he).2,(neq c hc).1,(neq c hc).2,ab]
  have sub : U⊆T := insert_subset (mem_image_of_mem _ (mem_filter.mp he).1) (insert_subset (mem_image_of_mem _ (mem_filter.mp hc).1)
    (insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))))
  have lo := card_le_card sub; change T.card=4; omega


private theorem six_pair_dominates (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b c : V) (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9)
    (six : (G.neighborFinset a∩G.neighborFinset b).card=6) :
    6≤(G.neighborFinset a∩G.neighborFinset c).card ∨ 6≤(G.neighborFinset b∩G.neighborFinset c).card := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N (i : V) := G.neighborFinset i
  let W := N a∪N b
  have low (i) (di : G.degree i=9) : N i⊆Aᶜ := fun x hx => mem_compl.mpr fun h =>
    (obstruction_profile G ht order cap bad).1 i (mem_filter.mpr ⟨mem_univ _,di⟩) x h ((G.mem_neighborFinset _ _).mp hx)
  have k := card_union_add_card_inter (N a) (N b)
  rw [show (N a).card=9 from (G.card_neighborFinset_eq_degree _).trans da,
      show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db,six] at k
  have join := card_union_add_card_inter W (N c)
  have bound := card_le_card (show W∪N c⊆Aᶜ from union_subset (union_subset (low a da) (low b db)) (low c dc))
  rw [card_compl,order,show A.card=7 from seven] at bound
  rw [show W.card=12 by dsimp [W]; omega,show (N c).card=9 from (G.card_neighborFinset_eq_degree _).trans dc,inter_comm W (N c)] at join
  have much : 6≤(N c∩W).card := by omega
  have side := meet_one_side G (N a) (N b) (N c) (fun x hx y hy => neighbor_independent G ht c x y hx hy)
    (seven_close_pair_cut_86 G ht order mass cap seven bad a b da db (Or.inl six)).1
  have le (S : Finset V) (incl : N c∩W⊆S) : 6≤(S∩N c).card :=
    much.trans (card_le_card fun x hx => mem_inter.mpr ⟨incl hx,(mem_inter.mp hx).1⟩)
  exact side.imp (le _) (le _)

set_option maxHeartbeats 1000000 in
/-- Every triangle-free graph on 22 vertices with 86 edges, maximum degree
at most nine and exactly seven vertices of degree nine admits the target cut. -/
theorem seven_nines_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (seven : (univ.filter (fun x => G.degree x=9)).card=7) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  by_contra bad
  let N (i : V) := G.neighborFinset i
  let A := univ.filter fun x => G.degree x=9
  let T := A.image N
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  obtain ⟨four,a,ha,b,hb,eight⟩ := seven_nines_exactly_four_86 G ht order mass cap seven bad
  change T.card=4 at four
  change (N a∩N b).card=8 at eight
  have ab : N a≠N b := by
    intro e; rw [e,inter_self,show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans (deg b hb)] at eight
    contradiction
  let W := N a∪N b
  let K := Aᶜ\W
  let D := A.filter fun i => ¬N i⊆W
  obtain ⟨many,k5,inc,perLow⟩ := eight_residual_budget G ht order mass cap seven bad a b (deg a ha) (deg b hb) eight
  change 4≤D.card at many; change K.card=5 at k5
  change 15≤∑ i∈A,(mask G K i).card at inc
  change ∀ k∈K,(mask G A k).card≤4 at perLow
  have memT (i) (hi : i∈A) : N i∈T := mem_image_of_mem _ hi
  let first : Finset (Finset V) := {N a,N b}
  have sfirst : first⊆T := insert_subset (memT a ha) (singleton_subset_iff.mpr (memT b hb))
  have rest := card_sdiff_of_subset sfirst
  rw [four,show first.card=2 from card_pair ab] at rest
  obtain ⟨S,hs,R,hr,sr⟩ := one_lt_card.mp (show 1<(T\first).card by omega)
  obtain ⟨st,so⟩ := mem_sdiff.mp hs; obtain ⟨rt,ro⟩ := mem_sdiff.mp hr
  obtain ⟨c,hc,rfl⟩ := mem_image.mp st; obtain ⟨d,hd,rfl⟩ := mem_image.mp rt
  have ca : N c≠N a := fun e => so (e ▸ mem_insert_self _ _)
  have cb : N c≠N b := fun e => so (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have da : N d≠N a := fun e => ro (e ▸ mem_insert_self _ _)
  have db : N d≠N b := fun e => ro (e ▸ mem_insert_of_mem (mem_singleton_self _))
  let U : Finset (Finset V) := {N c,N d,N a,N b}
  have u4 : U.card=4 := by simp [U,sr,ca,cb,da,db,ab]
  have subU : U⊆T := insert_subset (memT c hc) (insert_subset (memT d hd) sfirst)
  have eqU := eq_of_subset_of_card_le subU (show T.card≤U.card by omega)
  have types (i) (hi : i∈A) : N i=N c ∨ N i=N d ∨ N i=N a ∨ N i=N b := by
    have h : N i∈U := eqU.ge (memT i hi)
    simpa [U] using h
  let C := A.filter fun i => N i=N c
  let B := A.filter fun i => N i=N d
  have cd : Disjoint C B := disjoint_left.mpr fun i hi hj => sr ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have included : D⊆C∪B := by
    intro i hi
    obtain ⟨ai,out⟩ := mem_filter.mp hi
    rcases types i ai with e|e|e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨ai,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ai,e⟩)
    · exact False.elim (out (e ▸ subset_union_left))
    · exact False.elim (out (e ▸ subset_union_right))
  have subAB : C∪B⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have not8 : (N c∩N d).card≠8 := by
    intro e
    let E := A.filter fun i => ¬N i⊆N c∪N d
    have hi : 4≤E.card := seven_nines_eight_outside_86 G ht order mass cap seven bad c d (deg c hc) (deg d hd) e
    have subE : E⊆A\D := by
      intro i ih
      obtain ⟨ai,out⟩ := mem_filter.mp ih
      refine mem_sdiff.mpr ⟨ai,fun dm => ?_⟩
      rcases mem_union.mp (included dm) with ic|ib
      · exact out ((mem_filter.mp ic).2 ▸ subset_union_left)
      · exact out ((mem_filter.mp ib).2 ▸ subset_union_right)
    have bound := card_le_card subE
    rw [card_sdiff_of_subset (show D⊆A from filter_subset _ _),show A.card=7 from seven] at bound; omega
  let close (x y : V) := (N x∩N y).card=6 ∨ (N x∩N y).card=8
  have next (i) (hi : i∈A) (ci : N c≠N i) (di : N d≠N i) : close c i ∨ close d i := by
    by_contra! none
    have tr := seven_high_triple_overlap_86 G ht order mass cap seven bad c hc d hd i hi sr ci di
    change close c d ∨ close c i ∨ close d i at tr
    have six := ((tr.resolve_right (fun h => h.elim none.1 none.2)) : close c d).resolve_right not8
    have dom := six_pair_dominates G ht order mass cap seven bad c d i (deg c hc) (deg d hd) (deg i hi) six
    have lo := seven_far_pair_86 G ht order mass cap seven bad c hc i hi ci none.1
    have ro' := seven_far_pair_86 G ht order mass cap seven bad d hd i hi di none.2
    omega
  have tri (i) (hi : i∈A) (ia : N i≠N a) (ib : N i≠N b) : ¬(close i a ∧ close i b) := by
    rintro ⟨left,right⟩
    have sz (x) (hx : x∈A) : (N x).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg x hx)
    have ind (x) : Independent G (N x) := fun u hu v hv => neighbor_independent G ht x u v hu hv
    have link (x y) (hx : x∈A) (hy : y∈A) (yes : close x y) := (seven_close_pair_cut_86 G ht order mass cap seven bad x y (deg x hx) (deg y hy) yes).1
    exact no_three_complete_pairs G ht (N i) (N a) (N b) ia ib ab (sz i hi) (sz a ha) (sz b hb)
      (ind i) (ind a) (ind b) (link i a hi ha left) (link i b hi hb right) (link a b ha hb (Or.inr eight))
  have one := next a ha ca da; have two := next b hb cb db
  have touches : (close c a ∨ close c b) ∧ (close d a ∨ close d b) := by
    constructor
    · by_contra miss
      exact tri d hd da db ⟨one.resolve_left (fun h => miss (Or.inl h)),two.resolve_left (fun h => miss (Or.inr h))⟩
    · by_contra miss
      exact tri c hc ca cb ⟨one.resolve_right (fun h => miss (Or.inl h)),two.resolve_right (fun h => miss (Or.inr h))⟩
  have smallK (x) (hx : x∈A) (linked : close x a ∨ close x b) : (mask G K x).card≤3 := by
    have sub : N x∩K⊆N x\W := fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,(mem_sdiff.mp (mem_inter.mp hi).2).2⟩
    have bound := card_le_card sub
    have n := card_sdiff_add_card_inter (N x) W
    rw [show (N x).card=9 from (G.card_neighborFinset_eq_degree _).trans (deg x hx)] at n
    have f (y) (subY : N y⊆W) (l : close x y) : 6≤(N x∩W).card :=
      (show 6≤(N x∩N y).card by rcases l with h|h <;> omega).trans (card_le_card (show N x∩N y⊆N x∩W from fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, subY (mem_inter.mp h).2⟩))
    have min := linked.elim (f a subset_union_left) (f b subset_union_right)
    change (N x∩K).card≤3; omega
  let u := (mask G K c).card
  let v := (mask G K d).card
  have u3 : u≤3 := smallK c hc touches.1
  have v3 : v≤3 := smallK d hd touches.2
  have groups (i) (hi : i∈A) : (A.filter fun x => N x=N i).card≤3 := by
    by_contra! big
    have sub : A.filter (fun x => N x=N i)⊆univ.filter (fun x => N x=N i) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) i (deg i hi) (big.trans_le (card_le_card sub)))
  have hc3 : C.card≤3 := groups c hc
  have hb3 : B.card≤3 := groups d hd
  have outsideFirst : C.card+B.card≤5 := by
    have disj : Disjoint ({a,b}:Finset V) (C∪B) := by
      apply Finset.disjoint_left.mpr
      intro i hi h
      have t := mem_union.mp h
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact t.elim (fun k => ca (mem_filter.mp k).2.symm) (fun k => da (mem_filter.mp k).2.symm)
      · exact t.elim (fun k => cb (mem_filter.mp k).2.symm) (fun k => db (mem_filter.mp k).2.symm)
    have sub := card_le_card (union_subset (insert_subset ha (singleton_subset_iff.mpr hb)) subAB)
    rw [card_union_of_disjoint disj,card_union_of_disjoint cd,card_pair (fun e => ab (congrArg N e)),show A.card=7 from seven] at sub; omega
  have attach (i) (hi : i∈A\(C∪B)) : (mask G K i).card=0 := by
    obtain ⟨ai,out⟩ := mem_sdiff.mp hi
    have incl : N i⊆W := by
      by_contra no; exact out (included (mem_filter.mpr ⟨ai,no⟩))
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro x h; exact (mem_sdiff.mp (mem_inter.mp h).2).2 (incl (mem_inter.mp h).1)
  have split := sum_sdiff subAB (f:=fun i => (mask G K i).card)
  rw [sum_eq_zero attach,zero_add,sum_union cd,
      sum_congr rfl (fun i hi => show (mask G K i).card=u by change (N i∩K).card=(N c∩K).card; rw [(mem_filter.mp hi).2]),
      sum_congr rfl (fun i hi => show (mask G K i).card=v by change (N i∩K).card=(N d∩K).card; rw [(mem_filter.mp hi).2]),
      sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at split
  have sizes : C.card+B.card=5 ∧ u=3 ∧ v=3 := by
    have upper := Nat.add_le_add (Nat.mul_le_mul_left C.card u3) (Nat.mul_le_mul_left B.card v3)
    have uc : u=3 := by
      by_contra ne
      have upper' := Nat.add_le_add (Nat.mul_le_mul_left C.card (show u≤2 by omega)) (Nat.mul_le_mul_left B.card v3)
      omega
    have vc : v=3 := by
      by_contra ne
      have upper' := Nat.add_le_add (Nat.mul_le_mul_left C.card u3) (Nat.mul_le_mul_left B.card (show v≤2 by omega))
      omega
    exact ⟨by omega,uc,vc⟩
  have common : ∃ k∈mask G K c, k∈mask G K d := by
    by_contra! no
    have disj : Disjoint (mask G K c) (mask G K d) := disjoint_left.mpr no
    have bound := card_le_card (union_subset (show mask G K c⊆K from inter_subset_right) (show mask G K d⊆K from inter_subset_right))
    rw [card_union_of_disjoint disj,k5] at bound; change u+v≤5 at bound; omega
  obtain ⟨k,kc,kd⟩ := common
  have inRow (i) (ai : i∈A) (nk : k∈N i) : i∈mask G A k := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp nk).symm,ai⟩
  have all : C∪B⊆mask G A k := by
    intro i hi
    rcases mem_union.mp hi with ic|ib
    · exact inRow i (mem_filter.mp ic).1 ((mem_filter.mp ic).2 ▸ (show k∈N c from (mem_inter.mp kc).1))
    · exact inRow i (mem_filter.mp ib).1 ((mem_filter.mp ib).2 ▸ (show k∈N d from (mem_inter.mp kd).1))
  have bound := (card_le_card all).trans (perLow k (mem_inter.mp kc).2)
  rw [card_union_of_disjoint cd] at bound; omega

/-- The only possible count of degree-nine vertices remaining in the
86-edge stratum is six. These six vertices are pairwise nonadjacent. -/
theorem exactly_six (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    A.card=6 ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) := by
  intro A
  obtain ⟨six|seven,ind⟩ := FiveCut86.remaining_counts G sat order mass cap bad
  · exact ⟨six,ind⟩
  · exact (bad (seven_nines_cut_86 G sat.prop order mass cap seven)).elim

set_option maxHeartbeats 3500000 in
private theorem six_far_sum {p q r t i j k : ℕ} (B : TripleBudget 6 p q r t i j k) :
    (i≤3) → (j≤3) → (k≤3) → p+q+r=11+t ∧ i+j+k≤5 := by
  intro im jm km
  obtain ⟨⟨hp,P⟩,⟨hq,Q⟩,⟨hr,R⟩,T,ts,hi,hj,hk,cover,xp,xq,xr,cost⟩ := B
  have pl : 2≤p := by omega
  have ql : 2≤q := by omega
  have rl : 2≤r := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases t <;>
    (norm_num at * <;> omega)

/-- Three pairwise distinct high neighbourhoods with all overlaps at most
five cover all sixteen low vertices in a six-high obstruction. -/
theorem six_triple_cover (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter fun x => G.degree x=9).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    ∀ a∈A,∀ b∈A,∀ c∈A,N a≠N b → N a≠N c → N b≠N c →
      (N a∩N b).card≤5 → (N a∩N c).card≤5 → (N b∩N c).card≤5 → N a∪N b∪N c=Aᶜ := by
  classical
  intro A N a ha b hb c hc ab ac bc p5 q5 r5
  obtain ⟨budget,count⟩ := bounded_high_triple_budget_86 G ht order mass cap bad a ha b hb c hc ab ac bc p5 q5 r5
  have hA : A.card=6 := six
  let p := (N a∩N b).card
  let q := (N a∩N c).card
  let r := (N b∩N c).card
  let t := ((N a∩N b)∩N c).card
  change TripleBudget A.card p q r t _ _ _ at budget
  rw [hA] at budget
  have small (x) (hx : x∈A) : (A.filter fun y => N y=N x).card≤3 := by
    by_contra! many
    have sub : (A.filter fun y => N y=N x)⊆univ.filter (fun y => N y=N x) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) x (mem_filter.mp hx).2 (many.trans_le (card_le_card sub)))
  have eq := (six_far_sum budget (small a ha) (small b hb) (small c hc)).1
  change (N a∪N b∪N c).card+(p+q+r)=27+t at count
  have low (x : V) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h =>
    (obstruction_profile G ht order cap bad).1 x hx y h ((G.mem_neighborFinset _ _).mp hy)
  apply eq_of_subset_of_card_le (union_subset (union_subset (low a ha) (low b hb)) (low c hc))
  rw [card_compl,order,hA]; omega

/-- With six degree-nine vertices, four distinct high neighbourhoods
whose pairwise intersections all have size at most five suffice for the
seventeen-edge cut. -/
theorem six_four_far_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter fun x => G.degree x=9).card=6)
    (family : Finset (Finset V)) (four : 4≤family.card)
    (high : family⊆(univ.filter fun x => G.degree x=9).image (fun x => G.neighborFinset x))
    (far : ∀ S∈family,∀ R∈family,S≠R → (S∩R).card≤5) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let L := Aᶜ
  let N (x : V) := G.neighborFinset x
  have size : A.card=6 := six
  have l16 : L.card=16 := by simp [L,card_compl,order,size]
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have ia := (obstruction_profile G ht order cap bad).1
  have vol := volume_peel G Aᶜ A disjoint_compl_left
  rw [show Aᶜ∪A=univ by rw [union_comm,union_compl],independent_zero G A ia] at vol
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol
  rw [sum_congr rfl deg,sum_const,size,Nat.nsmul_eq_mul] at vol
  change 2*86+0=(∑ x∈L,(N x∩L).card)+2*(6*9) at vol
  obtain ⟨v,hv,many⟩ : ∃ v∈L,4≤(N v∩L).card := by
    by_contra! h
    have total := sum_le_sum (s:=L) (fun x hx => show (N x∩L).card≤3 by have := h x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,l16] at total; omega
  let inside := family.filter fun S => v∈S
  let outside := family\inside
  have single : inside.card≤1 := by
    apply card_le_one.mpr
    intro S hs R hr
    obtain ⟨sf,vs⟩ := mem_filter.mp hs
    obtain ⟨rf,vr⟩ := mem_filter.mp hr
    by_contra ne
    have bound := far S sf R rf ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (high sf)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (high rf)
    have low (x : V) (hx : x∈A) : N x⊆L := fun y hy => mem_compl.mpr fun h => ia x hx y h ((G.mem_neighborFinset _ _).mp hy)
    have avoid (x : V) (vx : v∈N x) : Disjoint (N v∩L) (N x) := disjoint_left.mpr fun y hy ny =>
      neighbor_independent G ht x v y vx ny ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have dis := Finset.disjoint_union_right.mpr ⟨avoid a vs,avoid b vr⟩
    have cnt := card_le_card (union_subset (show N v∩L⊆L from inter_subset_right) (union_subset (low a ha) (low b hb)))
    rw [card_union_of_disjoint dis,l16] at cnt
    have cover := card_union_add_card_inter (N a) (N b)
    have sz (i) (hi : i∈A) : (N i).card=9 := (G.card_neighborFinset_eq_degree i).trans (deg i hi)
    rw [sz a ha,sz b hb] at cover
    change (N a∩N b).card≤5 at bound; omega
  have outsideSize : 2<outside.card := by
    change 2<(family\inside).card
    rw [card_sdiff_of_subset (show inside⊆family from filter_subset _ _)]; omega
  obtain ⟨S,hs,R,hr,Z,hz,sr,sz,rz⟩ := two_lt_card.mp outsideSize
  have miss (T) (h : T∈outside) : T∈family ∧ v∉T :=
    ⟨(mem_sdiff.mp h).1,fun hit => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hit⟩)⟩
  obtain ⟨sf,vs⟩ := miss S hs; obtain ⟨rf,vr⟩ := miss R hr; obtain ⟨zf,vz⟩ := miss Z hz
  have bs := far S sf R rf sr; have bt := far S sf Z zf sz; have br := far R rf Z zf rz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (high sf)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (high rf)
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (high zf)
  have cov := six_triple_cover G ht order mass cap six bad a ha b hb c hc sr sz rz bs bt br
  exact (mem_union.mp (cov.ge hv)).elim (fun ab => (mem_union.mp ab).elim vs vr) vz

/-- A six-high obstruction either has two distinct neighbourhoods meeting
in six or eight vertices, or consists of two triples of twins whose
neighbourhoods meet in four or five vertices. -/
theorem six_alternatives (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter fun x => G.degree x=9).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N (i : V) := G.neighborFinset i
    let C (i : V) := A.filter fun j => N j=N i
    (∃ a∈A,∃ b∈A,(N a∩N b).card=6 ∨ (N a∩N b).card=8) ∨
      ∃ a∈A,∃ b∈A,N a≠N b ∧ (C a).card=3 ∧ (C b).card=3 ∧
        (∀ x∈A,N x=N a ∨ N x=N b) ∧ ((N a∩N b).card=4 ∨ (N a∩N b).card=5) := by
  classical
  intro A N C
  by_cases close : ∃ a∈A,∃ b∈A,(N a∩N b).card=6 ∨ (N a∩N b).card=8
  · exact Or.inl close
  right
  let T := A.image N
  have size : A.card=6 := six
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have far (a b) (ha : a∈A) (hb : b∈A) (ne : N a≠N b) : (N a∩N b).card≤5 := by
    obtain ⟨pos,_,sz,top,_,floor,_⟩ := high_pair_balance_86 G ht order mass cap bad b a (deg b hb) (deg a ha) ne.symm
    change 0<(N a\N b).card at pos
    change (N a\N b).card+(N a∩N b).card=9 at sz
    change _≤(N a\N b).card*(N a\N b).card at top
    change 8*(N a\N b).card+_≤A.card+2*_ at floor
    have no : ¬((N a∩N b).card=6 ∨ (N a∩N b).card=8) := fun h => close ⟨a,ha,b,hb,h⟩
    by_contra! many
    have two : (N a\N b).card=2 := by omega
    rw [two] at top floor; omega
  have t3 : T.card≤3 := by
    by_contra! many
    apply bad (six_four_far_cut G ht order mass cap six T many Subset.rfl ?_)
    intro S hs R hr sr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    exact far a b ha hb sr
  have capC (i) (hi : i∈A) : (C i).card≤3 := by
    by_contra! many
    have sub : C i⊆univ.filter (fun j => N j=N i) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) i (deg i hi) (many.trans_le (card_le_card sub)))
  have two : T.card≤2 := by
    by_contra! large
    obtain ⟨S,R,Z,sr,sz,rz,roots⟩ := card_eq_three.mp (show T.card=3 by omega)
    have liftRoot (U) (hu : U∈({S,R,Z}:Finset (Finset V))) : ∃ a∈A,N a=U := mem_image.mp (show U∈T by rw [roots]; exact hu)
    obtain ⟨a,ha,rfl⟩ := liftRoot S (by simp)
    obtain ⟨b,hb,rfl⟩ := liftRoot R (by simp)
    obtain ⟨c,hc,rfl⟩ := liftRoot Z (by simp)
    obtain ⟨budget,_⟩ := bounded_high_triple_budget_86 G ht order mass cap bad a ha b hb c hc sr sz rz
      (far a b ha hb sr) (far a c ha hc sz) (far b c hb hc rz)
    change TripleBudget A.card _ _ _ _ (C a).card (C b).card (C c).card at budget
    rw [size] at budget
    have small := (six_far_sum budget (capC a ha) (capC b hb) (capC c hc)).2
    have incl : A⊆C a∪C b∪C c := by
      intro i hi
      have h := mem_image_of_mem N hi; change N i∈T at h; rw [roots] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    have total := card_le_card incl
    have u := card_union_le (C a∪C b) (C c); have v := card_union_le (C a) (C b)
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have other : ∃ b∈A,N a≠N b := by
    by_contra! eq
    have sub : A⊆C a := fun i hi => mem_filter.mpr ⟨hi,(eq i hi).symm⟩
    have := card_le_card sub; have := capC a ha; omega
  obtain ⟨b,hb,ab⟩ := other
  have roots : {N a,N b}=T := eq_of_subset_of_card_le
    (insert_subset (mem_image_of_mem N ha) (singleton_subset_iff.mpr (mem_image_of_mem N hb))) (by rw [card_pair ab]; omega)
  have cover (x) (hx : x∈A) : N x=N a ∨ N x=N b := by
    have h := mem_image_of_mem N hx; change N x∈T at h; rw [←roots] at h
    simpa only [mem_insert,mem_singleton] using h
  have incl : A⊆C a∪C b := fun x hx => (cover x hx).elim
    (fun e => mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)) (fun e => mem_union_right _ (mem_filter.mpr ⟨hx,e⟩))
  have total := (card_le_card incl).trans (card_union_le _ _)
  have ca := capC a ha; have cb := capC b hb
  have sa : (C a).card=3 := by omega
  have sb : (C b).card=3 := by omega
  refine ⟨a,ha,b,hb,ab,sa,sb,cover,?_⟩
  have ia := (obstruction_profile G ht order cap bad).1
  have sub : C b⊆(N a)ᶜ := fun x hx => mem_compl.mpr fun hit => ia a ha x (mem_filter.mp hx).1 ((G.mem_neighborFinset _ _).mp hit)
  have ind : Independent G (C b) := fun x hx y hy => ia x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have gain := high_switch_budget_86 G ht order mass cap bad a (deg a ha) (C b) sub ind
  have same (x) (hx : x∈C b) : (mask G (N a) x).card=(N a∩N b).card := by
    change (N x∩N a).card=_
    rw [(mem_filter.mp hx).2,inter_comm]
  rw [sum_congr rfl (fun x hx => deg x (mem_filter.mp hx).1),sum_congr rfl same,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,sb] at gain
  have small := far a b ha hb ab
  change _+3*9≤A.card+2*(3*(N a∩N b).card) at gain
  omega

/-- The union of a pair meeting in six or eight gives an eighteen-edge cut.
Every low vertex outside the union has degree eight, and the two
exclusive parts are complete to each other. -/
theorem six_close_pair_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let W := S∪R
    (∀ x∈S\R, ∀ y∈R\S, G.Adj x y) ∧ (∑ z∈Wᶜ, (8-G.degree z))=0 ∧
      lossOn G univ (fun x => decide (x∈W))=36 := by
  classical
  intro S R W
  let P := S\R
  let Q := R\S
  let m := (R∩S).card
  let e := ∑ y∈Q, (G.neighborFinset y∩P).card
  let d := ∑ z∈Wᶜ,(8-G.degree z)
  have sr : S≠R := by
    intro eq; change (S∩R).card=6 ∨ (S∩R).card=8 at close
    rw [eq,inter_self,show R.card=9 from (G.card_neighborFinset_eq_degree b).trans db] at close
    omega
  obtain ⟨_,equal,t,hi,_,floor,identity⟩ := high_pair_balance_86 G ht order mass cap bad a b da db sr
  rw [six] at floor identity
  change P.card=Q.card at equal; change Q.card+m=9 at t
  change e≤Q.card*Q.card at hi
  change 8*Q.card+d≤6+2*e at floor
  change lossOn G univ (fun x => decide (x∈W))+16*Q.card+2*d=36+2*6+4*e at identity
  change (S∩R).card=6 ∨ (S∩R).card=8 at close
  rw [inter_comm S R] at close; change m=6 ∨ m=8 at close
  have casesQ : Q.card=3 ∨ Q.card=1 := by omega
  have facts : e=Q.card*Q.card ∧ d=0 ∧ lossOn G univ (fun x => decide (x∈W))=36 := by
    rcases casesQ with h|h <;> rw [h] at hi floor identity ⊢ <;> omega
  have total : e=∑ _∈Q,P.card := by rw [sum_const,Nat.nsmul_eq_mul,equal]; exact facts.1
  have rows := (sum_eq_sum_iff_of_le (s:=Q) (f:=fun y => (G.neighborFinset y∩P).card) (g:=fun _ => P.card)
    (fun _ _ => card_le_card inter_subset_right)).mp total
  refine ⟨?_,facts.2⟩
  · intro x hx y hy
    have eq := eq_of_subset_of_card_le (show G.neighborFinset y∩P⊆P from inter_subset_right) (rows y hy).ge
    have inside : x∈G.neighborFinset y∩P := by rw [eq]; exact hx
    exact ((G.mem_neighborFinset y x).mp (mem_inter.mp inside).1).symm

#print axioms six_alternatives
#print axioms seven_nines_cut_86
#print axioms exactly_six
#print axioms six_triple_cover
#print axioms six_four_far_cut
#print axioms six_close_pair_cut_86

end Erdos23AdjacentNine.SevenPairs86
