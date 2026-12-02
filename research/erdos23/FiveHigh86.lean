import ThreeIso86

/-! Pair and triple intersections of degree-nine neighbourhoods at 86 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveHigh86
open private Independent mask mask_disjoint transfer neighbor_independent
  equal_of_neighbor_subset deficit_identity split_row_coloring independent_zero from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem root_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9)  :
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    (∑ x∈S,G.degree x)=63+d ∧
    ∀ T⊆Sᶜ, Independent G T → (∑ x∈T,G.degree x)+d≤5+2*(∑ x∈T,n x) := by
  classical
  intro S n rem
  let A := univ.filter fun x => G.degree x=9
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S,G.degree x
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  change A.card=5 at fiveHigh
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  change (∑ x,δ x)=A.card+4 at total
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun h => ia a ha x (mem_filter.mpr ⟨mem_univ _,h⟩) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have balance : rem+68=A.card+w := by
    have part := sum_add_sum_compl S δ
    have h := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
    change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at h
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at h
    change _+rem=_ at part
    change _+w=_ at h
    omega
  refine ⟨by change w=63+rem; omega,?_⟩
  intro T out it
  have e := transfer G S T (disjoint_left.mpr fun x hx tx => (mem_compl.mp (out tx)) hx) ind it
  have fail : 34<lossOn G univ (fun x => decide (x∈S∪T)) := by by_contra! h; exact bad ⟨_,h⟩
  change _+2*(w+_)=2*G.edgeFinset.card+4*(∑ x∈T,n x) at e
  omega

private theorem pair_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (b : V) (db : G.degree b=9)
    (different : G.neighborFinset b≠G.neighborFinset a) :
    let S := G.neighborFinset a
    let k := (G.neighborFinset b ∩ S).card
    2≤k ∧ k≤5 ∧ 9+(∑ x∈Sᶜ,(8-G.degree x))≤5+2*k ∧
      4*(G.neighborFinset b \ S).card≤(∑ x∈G.neighborFinset b \ S,
        (G.neighborFinset x ∩ (S \ G.neighborFinset b)).card)+2 := by
  classical
  intro S k
  let n (x : V) := (G.neighborFinset x ∩ S).card
  let T := G.neighborFinset b \ S
  let d := ∑ x∈Sᶜ,(8-G.degree x)
  obtain ⟨_,gain⟩ := root_budget G sat order mass cap fiveHigh bad a da
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ob : b∈Sᶜ := mem_compl.mpr fun hb => ia a (by simp [da]) b (by simp [db])
    ((G.mem_neighborFinset _ _).mp hb)
  have singleton := gain {b} (singleton_subset_iff.mpr ob) (fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _)
  simp only [sum_singleton,db] at singleton
  change 9+d≤5+2*k at singleton
  have sz := card_sdiff_add_card_inter (G.neighborFinset b) S
  change T.card+k=_ at sz
  rw [G.card_neighborFinset_eq_degree,db] at sz
  have pos : 0<T.card := by
    obtain ⟨z,hz,no⟩ := not_subset.mp (fun sub => different (equal_of_neighbor_subset G sat sub))
    exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,no⟩⟩
  have out : T⊆Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have ind : Independent G T := fun x hx y hy =>
    neighbor_independent G sat.prop b x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have switch := gain T out ind
  change (∑ x∈T,G.degree x)+d≤5+2*(∑ x∈T,n x) at switch
  have deficit := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) out
  change _≤d at deficit
  have floor := sum_le_sum (s:=T) fun x _ => show 8≤G.degree x+(8-G.degree x) by omega
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have row (x) (hx : x∈T) : n x≤T.card := by
    have sub : mask G S b ∪ mask G S x ⊆ S := union_subset inter_subset_right inter_subset_right
    have bound := card_le_card sub
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp
      (mem_sdiff.mp hx).1))] at bound
    have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
    change k+n x≤S.card at bound
    omega
  have total := sum_le_sum (s:=T) row
  simp only [sum_const,Nat.nsmul_eq_mul] at total
  have many : 4≤T.card := by
    by_contra! few
    rcases (show T.card=1 ∨ T.card=2 ∨ T.card=3 by omega) with e|e|e <;>
      rw [e] at total floor <;> omega
  have same (x) (hx : x∈T) : G.neighborFinset x ∩ S =
      G.neighborFinset x ∩ (S \ G.neighborFinset b) := by
    ext y
    constructor
    · intro h
      obtain ⟨xy,ys⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨xy,mem_sdiff.mpr ⟨ys,fun yb =>
        neighbor_independent G sat.prop b x y (mem_sdiff.mp hx).1 yb
          ((G.mem_neighborFinset _ _).mp xy)⟩⟩
    · intro h
      exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
  have eq := sum_congr (s₁:=T) rfl fun x hx => congrArg Finset.card (same x hx)
  change (∑ x∈T,n x)=_ at eq
  refine ⟨by omega,by omega,singleton,?_⟩
  change 4*T.card≤(∑ x∈T,(G.neighborFinset x ∩ (S \ G.neighborFinset b)).card)+2
  omega

private theorem outside_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (z : V)
    (outside : z∈(G.neighborFinset a)ᶜ) : 2≤(G.neighborFinset z ∩ G.neighborFinset a).card := by
  classical
  have gain := (root_budget G sat order mass cap fiveHigh bad a da).2 {z}
    (singleton_subset_iff.mpr outside) (fun i hi j hj => by
      rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _)
  simp only [sum_singleton] at gain
  have lower := single_le_sum (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) outside
  omega

/-- Distinct high neighbourhoods have three to five common neighbours.
An overlap of three leaves at most two units of deficit outside either root neighbourhood. -/
theorem distinct_high_overlap (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (b : V) (db : G.degree b=9)
    (different : G.neighborFinset b≠G.neighborFinset a) :
    let S := G.neighborFinset a
    let k := (G.neighborFinset b ∩ S).card
    (3≤k ∧ k≤5) ∧ (k=3 → (∑ x∈Sᶜ,(8-G.degree x))≤2) := by
  classical
  intro S k
  let R := G.neighborFinset b
  let A := univ.filter fun x => G.degree x=9
  let F := R∩S
  let δ (x : V) := 8-G.degree x
  change A.card=5 at fiveHigh
  obtain ⟨two,upper,da',_⟩ := pair_budget G sat order mass cap fiveHigh bad a da b db different
  change 2≤k at two
  change k≤5 at upper
  change 9+(∑ x∈Sᶜ,δ x)≤5+2*k at da'
  refine ⟨⟨?_,upper⟩,fun h => by change (∑ x∈Sᶜ,δ x)≤2; omega⟩
  by_contra! few
  have eq : k=2 := by omega
  have db' := (pair_budget G sat order mass cap fiveHigh bad b db a da different.symm).2.2.1
  rw [inter_comm (G.neighborFinset a) (G.neighborFinset b)] at db'
  change 9+(∑ x∈Rᶜ,δ x)≤5+2*k at db'
  have zero (x) (out : x∈Fᶜ) : δ x=0 := by
    by_cases hx : x∈R
    · have miss : x∈Sᶜ := mem_compl.mpr fun h => (mem_compl.mp out) (mem_inter.mpr ⟨hx,h⟩)
      have := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) miss
      omega
    · have := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hx)
      omega
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ne : a≠b := by rintro rfl; exact different rfl
  have small (x) (hx : x∈F) : δ x≤4 := by
    suffices 4≤G.degree x by dsimp [δ]; omega
    by_cases allHigh : A⊆G.neighborFinset x
    · have h := card_le_card allHigh
      rw [G.card_neighborFinset_eq_degree] at h
      omega
    obtain ⟨h,hh,miss⟩ := not_subset.mp allHigh
    have missed : x∈(G.neighborFinset h)ᶜ := mem_compl.mpr fun e => miss
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm)
    have row := outside_two G sat order mass cap fiveHigh bad h (mem_filter.mp hh).2 x missed
    let U := G.neighborFinset x∩G.neighborFinset h
    have pair : ({a,b} : Finset V)⊆G.neighborFinset x := by
      apply insert_subset_iff.mpr
      exact ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).2).symm,
        singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).symm)⟩
    have dis : Disjoint U {a,b} := disjoint_left.mpr fun y hy py => by
      have yh : y∈A := by
        rcases mem_insert.mp py with rfl|hb
        · exact mem_filter.mpr ⟨mem_univ _,da⟩
        · simp [mem_singleton.mp hb, A,db]
      exact ia h hh y yh ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).2)
    have total := card_le_card (union_subset (show U⊆G.neighborFinset x from inter_subset_left) pair)
    rw [card_union_of_disjoint dis,card_pair ne,G.card_neighborFinset_eq_degree] at total
    change 2≤U.card at row
    omega
  have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  change (∑ x,δ x)=A.card+4 at total
  have split := sum_add_sum_compl F δ
  rw [sum_eq_zero zero,add_zero] at split
  have bound := sum_le_sum small
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  change F.card=2 at eq
  omega

#print axioms distinct_high_overlap

private theorem missing_rectangle (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (I : Finset V) (ind : Independent G I) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    (I∩(S\R)).card*(I∩(R\S)).card≤2 := by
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
  have lower := (pair_budget G sat order mass cap fiveHigh bad a da b db ne.symm).2.2.2
  change 4*Q.card≤(∑ x∈Q,(mask G P x).card)+2 at lower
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
  change h*(I∩Q).card≤2
  rw [mul_comm h]; omega

private structure Budget (p q r t i j k : ℕ) : Prop where
  hp : 3≤p ∧ p≤5
  hq : 3≤q ∧ q≤5
  hr : 3≤r ∧ r≤5
  small : t≤5
  triple : t≤p ∧ t≤q ∧ t≤r
  hi : 1 ≤ i
  hj : 1 ≤ j
  hk : 1 ≤ k
  cover : 10+t≤p+q+r
  xp : p=5 → (q-t)*(r-t)≤2
  xq : q=5 → (p-t)*(r-t)≤2
  xr : r=5 → (p-t)*(q-t)≤2
  cost : (p-t)*(4+k-p)+(q-t)*(4+j-q)+(r-t)*(4+i-r)+t*(13+t-(p+q+r))≤9

private theorem triple_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    let t := ((N a∩N b)∩N c).card
    Budget p q r t (C a).card (C b).card (C c).card ∧
      ((N a∪N b)∪N c).card+(p+q+r)=27+t := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r t
  change A.card=5 at fiveHigh
  let F := (N a∩N b)∩N c
  let D (x y z : V) := (N x∩N y)\N z
  let δ (x : V) := 8-G.degree x
  have deg (z) (hz : z∈A) : G.degree z=9 := (mem_filter.mp hz).2
  have nine (z) (hz : z∈A) : (N z).card=9 := (G.card_neighborFinset_eq_degree _).trans (deg z hz)
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have out (x) (hx : x∈A) (y) (hy : y∈A) : x∉N y := fun h =>
    ia y hy x hx ((G.mem_neighborFinset _ _).mp h)
  have ind (z) : Independent G (N z) := fun x hx y hy => neighbor_independent G sat.prop z x y hx hy
  have pos (z) (hz : z∈A) : 1≤(C z).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have hp := (distinct_high_overlap G sat order mass cap fiveHigh bad b (deg b hb) a (deg a ha) ab).1
  have hq := (distinct_high_overlap G sat order mass cap fiveHigh bad c (deg c hc) a (deg a ha) ac).1
  have hr := (distinct_high_overlap G sat order mass cap fiveHigh bad c (deg c hc) b (deg b hb) bc).1
  change 3≤p ∧ p≤5 at hp
  change 3≤q ∧ q≤5 at hq
  change 3≤r ∧ r≤5 at hr
  have tr (x y z : Finset V) : (x∩z)∩y=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have rotate (x y z : Finset V) : (y∩z)∩x=(x∩y)∩z := by ext; simp only [mem_inter]; tauto
  have sizeD (x y z : V) : (D x y z).card+((N x∩N y)∩N z).card=(N x∩N y).card :=
    card_sdiff_add_card_inter _ _
  have size1 := sizeD a b c; have size2 := sizeD a c b; have size3 := sizeD b c a
  rw [tr] at size2; rw [rotate (N a) (N b) (N c)] at size3
  change (D a b c).card+t=p at size1; change (D a c b).card+t=q at size2; change (D b c a).card+t=r at size3
  have prod (x y z) (hx : x∈A) (hy : y∈A) (m : (N x∩N y).card=5) :
      (D x z y).card*(D y z x).card≤2 := by
    have e := missing_rectangle G sat order mass cap fiveHigh bad x y (deg x hx) (deg y hy) m (N z) (ind z)
    change ((N z)∩(N x\N y)).card*((N z)∩(N y\N x)).card≤2 at e
    have eq (u v) : N z∩(N u\N v)=D u z v := by ext; simp only [D,mem_inter,mem_sdiff]; tauto
    rwa [eq,eq] at e
  have flipD (x y z) : D x y z=D y x z := by dsimp [D]; rw [inter_comm]
  have prod1 (h : p=5) : (q-t)*(r-t)≤2 := by
    have e := prod a b c ha hb h
    rwa [show q-t=(D a c b).card by omega,show r-t=(D b c a).card by omega]
  have prod2 (h : q=5) : (p-t)*(r-t)≤2 := by
    have e := prod a c b ha hc h; rw [flipD c b a] at e
    rwa [show p-t=(D a b c).card by omega,show r-t=(D b c a).card by omega]
  have prod3 (h : r=5) : (p-t)*(q-t)≤2 := by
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

set_option maxHeartbeats 4000000 in
private theorem classify (p q r t i j k : ℕ) (budget : Budget p q r t i j k) :
    ((i=1 ∧ j=1) ∨ (i=1 ∧ k=1) ∨ (j=1 ∧ k=1)) ∧ (
      (t=3 ∧ ((p=5 ∧ q=5 ∧ (r=3 ∨ r=4)) ∨ (p=5 ∧ r=5 ∧ (q=3 ∨ q=4)) ∨
        (q=5 ∧ r=5 ∧ (p=3 ∨ p=4)))) ∨ (t=4 ∧ p=5 ∧ q=5 ∧ r=5)) := by
  obtain ⟨⟨p0,p1⟩,⟨q0,q1⟩,⟨r0,r1⟩,small,tr,hi,hj,hk,cover,xp,xq,xr,cost⟩ := budget
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases t <;>
    norm_num at * <;> omega

/-- Three distinct high neighbourhoods have pairwise overlaps (3,5,5) or (4,5,5)
with triple overlap three, or (5,5,5) with triple overlap four. At least two of
the three neighbourhoods occur at a single high vertex. -/
theorem triple_intersections (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N := G.neighborFinset
    let C (a : V) := A.filter fun b => N b=N a
    ∀ a∈A, ∀ b∈A, ∀ c∈A, N a≠N b → N a≠N c → N b≠N c →
    let p := (N a∩N b).card
    let q := (N a∩N c).card
    let r := (N b∩N c).card
    let t := ((N a∩N b)∩N c).card
    (((C a).card=1 ∧ (C b).card=1) ∨ ((C a).card=1 ∧ (C c).card=1) ∨ ((C b).card=1 ∧ (C c).card=1)) ∧ (
      (t=3 ∧ ((p=5 ∧ q=5 ∧ (r=3 ∨ r=4)) ∨ (p=5 ∧ r=5 ∧ (q=3 ∨ q=4)) ∨
        (q=5 ∧ r=5 ∧ (p=3 ∨ p=4)))) ∨ (t=4 ∧ p=5 ∧ q=5 ∧ r=5)) := by
  classical
  intro A N C a ha b hb c hc ab ac bc p q r t
  exact classify p q r t (C a).card (C b).card (C c).card
    (triple_budget G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc).1

#print axioms triple_intersections

/-- Among the sixteen possible edges between the exclusive sides of a pair
with overlap five, at least fourteen are present. -/
theorem exclusive_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (overlap : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let P := G.neighborFinset a \ G.neighborFinset b
    let Q := G.neighborFinset b \ G.neighborFinset a
    P.card=4 ∧ Q.card=4 ∧ 14≤∑ x∈Q,(G.neighborFinset x∩P).card := by
  classical
  intro P Q
  have ac : (G.neighborFinset a).card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have bc : (G.neighborFinset b).card=9 := (G.card_neighborFinset_eq_degree b).trans db
  have ne : G.neighborFinset b≠G.neighborFinset a := by
    intro e
    rw [e,inter_self,ac] at overlap
    omega
  have p := card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have q := card_sdiff_add_card_inter (G.neighborFinset b) (G.neighborFinset a)
  rw [inter_comm (G.neighborFinset b),overlap,bc] at q
  rw [overlap,ac] at p
  change Q.card+5=9 at q
  change P.card+5=9 at p
  have bound := (pair_budget G sat order mass cap fiveHigh bad a da b db ne).2.2.2
  change 4*Q.card≤(∑ x∈Q,(G.neighborFinset x∩P).card)+2 at bound
  omega

#print axioms exclusive_edges

set_option maxHeartbeats 1500000 in
/-- A pair of high neighbourhoods with three common neighbours gives a cut
with at most seventeen monochromatic edges. -/
theorem three_overlap_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (overlap : (G.neighborFinset a∩G.neighborFinset b).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let S := N a
  let R := N b
  let Q := R \ S
  let W := S∪Q
  let U := W∪A
  let K := Uᶜ
  change A.card=5 at fiveHigh
  change (S∩R).card=3 at overlap
  have ac : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have bc : R.card=9 := (G.card_neighborFinset_eq_degree b).trans db
  have ne : S≠R := by intro eq; rw [eq,inter_self,bc] at overlap; omega
  have ab : a≠b := by rintro rfl; exact ne rfl
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have ia := (obstruction_profile G sat.prop order cap bad).1
  change Independent G A at ia
  have deg (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have outside (x) (hx : x∈A) : x∈Sᶜ := mem_compl.mpr fun h => ia a ha x hx ((G.mem_neighborFinset _ _).mp h)
  have dis : Disjoint S Q := disjoint_left.mpr fun x hx hq => (mem_sdiff.mp hq).2 hx
  have wa : Disjoint W A := disjoint_left.mpr fun x hw hx => (mem_union.mp hw).elim
    (fun h => mem_compl.mp (outside x hx) h)
    (fun h => ia b hb x hx ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1))
  have rs : (R∩S).card=3 := by rwa [inter_comm]
  have qc : Q.card=6 := by
    have eq := card_sdiff_add_card_inter R S
    change Q.card+(R∩S).card=R.card at eq
    omega
  have kc : K.card=2 := by
    change Uᶜ.card=2
    rw [card_compl,order,show U.card=W.card+A.card from card_union_of_disjoint wa,
      show W.card=S.card+Q.card from card_union_of_disjoint dis,ac,qc,fiveHigh]
  -- Two copies of b's neighbourhood would cost eighteen in the switch at a,
  -- while their six attachments permit at most seventeen.
  have uniqueB (x) (hx : x∈A) (xb : x≠b) : N x≠R := by
    intro same
    let T : Finset V := {x,b}
    have sub : T⊆A := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hb⟩
    have gain := (root_budget G sat order mass cap fiveHigh bad a da).2 T
      (fun y hy => outside y (sub hy)) (fun y hy z hz => ia y (sub hy) z (sub hz))
    have eq (y) (hy : y∈T) : (N y∩S).card=3 := by
      rcases mem_insert.mp hy with rfl|e
      · rwa [same]
      · rwa [mem_singleton.mp e]
    change (∑ y∈T,G.degree y)+_≤5+2*(∑ y∈T,(N y∩S).card) at gain
    rw [sum_congr rfl (fun y hy => deg y (sub hy)),sum_congr rfl eq,sum_const,sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,show T.card=2 from card_pair xb] at gain
    omega
  let row (x : V) := min (mask G S x).card (mask G Q x).card
  have fromS (x) (same : N x=S) : row x=0 := by
    have eq : N x∩Q=∅ := same ▸ disjoint_iff_inter_eq_empty.mp dis
    change min _ (N x∩Q).card=0
    rw [eq,card_empty,Nat.min_zero]
  have atB : row b≤3 := by
    change min (R∩S).card _≤3
    exact (min_le_left _ _).trans rs.le
  have other (x) (hx : x∈A) (xb : x≠b) : row x≤2 := by
    by_cases same : N x=S
    · rw [fromS x same]; omega
    have diff := uniqueB x hx xb
    have shape := (triple_intersections G sat order mass cap fiveHigh bad a ha b hb x hx ne (Ne.symm same) (Ne.symm diff)).2
    change ((_∧_) ∨ (_∧_)) at shape
    have tr : ((S∩R)∩N x).card=3 ∧ (R∩N x).card=5 := by
      change (((S∩R)∩N x).card=3 ∧ _) ∨ _ at shape
      dsimp only [S,R,N] at overlap ⊢
      dsimp only [S,R,N] at shape
      omega
    have split := card_sdiff_add_card_inter (R∩N x) S
    have ex : (R∩N x) \ S=N x∩Q := by ext; simp only [Q,mem_sdiff,mem_inter]; tauto
    have both : (R∩N x)∩S=(S∩R)∩N x := by ext; simp only [mem_inter]; tauto
    rw [ex,both,tr.1,tr.2] at split
    exact (min_le_right _ _).trans (show (N x∩Q).card≤2 by omega)
  let T := (A.erase a).erase b
  have bin : b∈A.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have tc : T.card=3 := by
    change ((A.erase a).erase b).card=3
    rw [card_erase_of_mem bin,card_erase_of_mem ha,fiveHigh]
  have lim := sum_le_sum (s:=T) (fun x hx => other x (mem_erase.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1)
  rw [sum_const,Nat.nsmul_eq_mul,tc] at lim
  have ea := sum_erase_add A row ha
  have eb := sum_erase_add (A.erase a) row bin
  change (∑ x∈T,row x)+row b=_ at eb
  rw [fromS a rfl] at ea
  have rows : (∑ x∈A,row x)≤9 := by omega
  have ip : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have iq : Independent G Q := fun x hx y hy =>
    neighbor_independent G sat.prop b x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  obtain ⟨color,cost⟩ := split_row_coloring G S Q A dis wa ip ia
  rw [independent_zero G Q iq] at cost
  change lossOn G U color=0+2*(∑ x∈A,row x) at cost
  obtain ⟨final,full⟩ := extend_cut G U K color disjoint_compl_right
  change lossOn G (U∪Uᶜ) final≤_ at full
  rw [union_compl] at full
  have limK := sum_le_sum (s:=K) (fun x _ => show 2*(G.degree x/2)≤8 by have := cap x; omega)
  rw [sum_const,Nat.nsmul_eq_mul,kc] at limK
  exact bad ⟨final,by omega⟩

#print axioms three_overlap_cut

/-- A hypothetical five-high obstruction has only four- and five-point overlaps.
Every triple of distinct neighbourhoods covers sixteen vertices. Its common
neighbours belong to a set of at most four vertices of degree at most six. -/
theorem remaining_intersections (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let L := univ.filter fun x => G.degree x≤6
    let N := G.neighborFinset
    L.card≤4 ∧
    (∀ a∈A,∀ b∈A,N a≠N b → (N a∩N b).card=4 ∨ (N a∩N b).card=5) ∧
    ∀ a∈A,∀ b∈A,∀ c∈A,N a≠N b → N a≠N c → N b≠N c →
      let p := (N a∩N b).card
      let q := (N a∩N c).card
      let r := (N b∩N c).card
      let F := (N a∩N b)∩N c
      ((N a∪N b)∪N c).card=16 ∧ F⊆L ∧
      ((F.card=3 ∧ ((p=4 ∧ q=5 ∧ r=5) ∨ (p=5 ∧ q=4 ∧ r=5) ∨ (p=5 ∧ q=5 ∧ r=4))) ∨
       (F.card=4 ∧ p=5 ∧ q=5 ∧ r=5)) := by
  classical
  intro A L N
  change A.card=5 at fiveHigh
  let δ (x : V) := 8-G.degree x
  have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  change (∑ x,δ x)=A.card+4 at total
  have low := sum_le_sum (s:=L) fun x hx => show 2≤δ x by
    have h : G.degree x≤6 := (mem_filter.mp hx).2
    dsimp [δ]; omega
  rw [sum_const,Nat.nsmul_eq_mul] at low
  have bound := sum_le_univ_sum_of_nonneg (s:=L) (f:=δ) (fun _ => Nat.zero_le _)
  have pair (a) (ha : a∈A) (b) (hb : b∈A) (ab : N a≠N b) :
      (N a∩N b).card=4 ∨ (N a∩N b).card=5 := by
    have lim := (distinct_high_overlap G sat order mass cap fiveHigh bad b (mem_filter.mp hb).2 a (mem_filter.mp ha).2 ab).1
    have no : (N a∩N b).card≠3 := fun eq => bad (three_overlap_cut G sat order mass cap fiveHigh
      a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 eq)
    change 3≤(N a∩N b).card ∧ (N a∩N b).card≤5 at lim
    omega
  refine ⟨by omega,pair,?_⟩
  intro a ha b hb c hc ab ac bc p q r F
  let W := (N a∪N b)∪N c
  have shapes := (triple_intersections G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc).2
  have count := (triple_budget G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc).2
  change W.card+(p+q+r)=27+F.card at count
  change (F.card=3 ∧ ((p=5 ∧ q=5 ∧ (r=3 ∨ r=4)) ∨ (p=5 ∧ r=5 ∧ (q=3 ∨ q=4)) ∨
    (q=5 ∧ r=5 ∧ (p=3 ∨ p=4)))) ∨ (F.card=4 ∧ p=5 ∧ q=5 ∧ r=5) at shapes
  have hp : p=4 ∨ p=5 := pair a ha b hb ab
  have hq : q=4 ∨ q=5 := pair a ha c hc ac
  have hr : r=4 ∨ r=5 := pair b hb c hc bc
  have w16 : W.card=16 := by omega
  refine ⟨w16,?_,by omega⟩
  intro v hv
  have sub : N v⊆Wᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro yw
    have vy := (G.mem_neighborFinset _ _).mp hy
    rcases mem_union.mp yw with yab|yc
    · rcases mem_union.mp yab with ya|yb
      · exact neighbor_independent G sat.prop a v y (mem_inter.mp (mem_inter.mp hv).1).1 ya vy
      · exact neighbor_independent G sat.prop b v y (mem_inter.mp (mem_inter.mp hv).1).2 yb vy
    · exact neighbor_independent G sat.prop c v y (mem_inter.mp hv).2 yc vy
  have le := card_le_card sub
  rw [card_compl,order,w16] at le
  change (G.neighborFinset v).card≤6 at le
  exact mem_filter.mpr ⟨mem_univ _,(G.card_neighborFinset_eq_degree v) ▸ le⟩

#print axioms remaining_intersections

end Erdos23AdjacentNine.FiveHigh86
