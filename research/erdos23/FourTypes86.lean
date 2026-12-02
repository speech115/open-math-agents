import FiveHigh86

/-! Four distinct degree-nine neighbourhoods force a seventeen-edge cut in the five-high case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourTypes86
open private Independent neighbor_independent from AdjacentNine
open private FiveHigh86.triple_budget from FiveHigh86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem triple_count (S R T : Finset V) :
    ((S∪R)∪T).card+((S∩R).card+(S∩T).card+(R∩T).card)
      =S.card+R.card+T.card+((S∩R)∩T).card := by
  classical
  have h := card_union_add_card_inter S R
  have g := card_union_add_card_inter (S∪R) T
  have e := card_union_add_card_inter (S∩T) (R∩T)
  rw [← union_inter_distrib_right] at e
  have eq : (S∩T)∩(R∩T)=(S∩R)∩T := by ext; simp only [mem_inter]; tauto
  rw [eq] at e
  omega

omit [Fintype V] in
private theorem four_count (S R T U : Finset V) :
    (((S∪R)∪T)∪U).card+((S∩R).card+(S∩T).card+(S∩U).card+
      (R∩T).card+(R∩U).card+(T∩U).card)+(((S∩R)∩T)∩U).card =
    S.card+R.card+T.card+U.card+(((S∩R)∩T).card+((S∩R)∩U).card+
      ((S∩T)∩U).card+((R∩T)∩U).card) := by
  classical
  have h := triple_count S R T
  have u := card_union_add_card_inter ((S∪R)∪T) U
  have k := triple_count (S∩U) (R∩U) (T∩U)
  have pair (X Y : Finset V) : (X∩U)∩(Y∩U)=(X∩Y)∩U := by ext; simp only [mem_inter]; tauto
  simp only [pair,← union_inter_distrib_right] at k
  omega

private def Shape (p q r t : ℕ) : Prop :=
  (t=3 ∧ ((p=4 ∧ q=5 ∧ r=5) ∨ (p=5 ∧ q=4 ∧ r=5) ∨ (p=5 ∧ q=5 ∧ r=4))) ∨
  (t=4 ∧ p=5 ∧ q=5 ∧ r=5)

/-- The four triple profiles and inclusion-exclusion force a common three-set,
a union of size seventeen, and one four-point pair in every triple. -/
private theorem numerical {ab ac ad bc bd cd abc abd acd bcd w f : ℕ}
    (h : Shape ab ac bc abc) (i : Shape ab ad bd abd)
    (j : Shape ac ad cd acd) (k : Shape bc bd cd bcd)
    (w17 : w≤17) (a : f≤abc) (b : f≤abd) (c : f≤acd) (d : f≤bcd)
    (balance : w+(ab+ac+ad+bc+bd+cd)+f=36+(abc+abd+acd+bcd)) :
    f=3 ∧ w=17 ∧ abc=3 ∧ (ab=4 ∨ ac=4 ∨ bc=4) := by
  unfold Shape at *
  omega

private theorem four_roots (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N (x : V) := G.neighborFinset x
    ∀ a∈A,∀ b∈A,∀ c∈A,∀ d∈A, N a≠N b → N a≠N c → N a≠N d →
      N b≠N c → N b≠N d → N c≠N d → False := by
  classical
  intro A N a ha b hb c hc d hd ab ac ad bc bd cd
  let W := ((N a∪N b)∪N c)∪N d
  let F := ((N a∩N b)∩N c)∩N d
  let m (x y : V) := (N x∩N y).card
  let I (x y z : V) := (N x∩N y)∩N z
  let δ (x : V) := 8-G.degree x
  change A.card=5 at fiveHigh
  have ia := (obstruction_profile G sat.prop order cap bad).1
  change Independent G A at ia
  have deg (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have nine (x) (hx : x∈A) : (N x).card=9 := (G.card_neighborFinset_eq_degree x).trans (deg x hx)
  have excludes (x) (hx : x∈A) : N x⊆Aᶜ := fun y hy => mem_compl.mpr fun h =>
    ia x hx y h ((G.mem_neighborFinset _ _).mp hy)
  have subW : W⊆Aᶜ := union_subset (union_subset (union_subset (excludes a ha) (excludes b hb))
    (excludes c hc)) (excludes d hd)
  have w17 := card_le_card subW
  rw [card_compl,order,fiveHigh] at w17
  have triple (x y z) (hx : x∈A) (hy : y∈A) (hz : z∈A)
      (xy : N x≠N y) (xz : N x≠N z) (yz : N y≠N z) :
      Shape (m x y) (m x z) (m y z) (I x y z).card :=
    ((FiveHigh86.remaining_intersections G sat order mass cap fiveHigh bad).2.2
      x hx y hy z hz xy xz yz).2.2
  have core1 : F⊆I a b c := inter_subset_left
  have core2 : F⊆I a b d := by intro x hx; simp only [F,I,mem_inter] at *; tauto
  have core3 : F⊆I a c d := by intro x hx; simp only [F,I,mem_inter] at *; tauto
  have core4 : F⊆I b c d := by intro x hx; simp only [F,I,mem_inter] at *; tauto
  have eq := four_count (N a) (N b) (N c) (N d)
  rw [nine a ha,nine b hb,nine c hc,nine d hd] at eq
  obtain ⟨f3,wSize,tr3,short⟩ := numerical (triple a b c ha hb hc ab ac bc)
    (triple a b d ha hb hd ab ad bd) (triple a c d ha hc hd ac ad cd)
    (triple b c d hb hc hd bc bd cd) w17 (card_le_card core1) (card_le_card core2)
    (card_le_card core3) (card_le_card core4) eq
  -- The common three vertices spend the entire deficit, since none can see W.
  have only (u) (uf : u∈F) : N u⊆Wᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro yw
    have uy := (G.mem_neighborFinset _ _).mp hy
    simp only [W,mem_union] at yw
    simp only [F,mem_inter] at uf
    rcases yw with ((ya|yb)|yc)|yd
    · exact neighbor_independent G sat.prop a u y uf.1.1.1 ya uy
    · exact neighbor_independent G sat.prop b u y uf.1.1.2 yb uy
    · exact neighbor_independent G sat.prop c u y uf.1.2 yc uy
    · exact neighbor_independent G sat.prop d u y uf.2 yd uy
  have spends := sum_le_sum (s:=F) (fun u uf => show 3≤δ u by
    have h := card_le_card (only u uf)
    rw [card_compl,order,wSize] at h
    change (G.neighborFinset u).card≤5 at h
    rw [G.card_neighborFinset_eq_degree] at h
    dsimp [δ]; omega)
  rw [sum_const,Nat.nsmul_eq_mul,f3] at spends
  have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  change (∑ u,δ u)=A.card+4 at total
  have split := sum_add_sum_compl F δ
  have outside (u) (out : u∉F) : 8≤G.degree u := by
    have h := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) (mem_compl.mpr out)
    have z : δ u=0 := by omega
    dsimp [δ] at z
    omega
  have eqF : F=I a b c := eq_of_subset_of_card_le core1 (by omega)
  -- One further vertex belongs to the four-point pair and misses the third
  -- root. Its entire neighbourhood lies in an eight-set that contains that root.
  have impossible (x y z : V) (hx : x∈A) (hy : y∈A) (hz : z∈A)
      (small : m x y=4) (core : F=I x y z) : False := by
    have extra : ¬N x∩N y⊆F := by
      intro sub
      have h := card_le_card sub
      change m x y≤F.card at h
      omega
    obtain ⟨v,vxy,vf⟩ := not_subset.mp extra
    have vz : v∉N z := fun e => vf (core ▸ mem_inter.mpr ⟨vxy,e⟩)
    have missed : z∉N v := fun e => vz ((G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp e).symm)
    let B := (N x∪N y)ᶜ
    have b8 : B.card=8 := by
      have h := card_union_add_card_inter (N x) (N y)
      rw [nine x hx,nine y hy] at h
      change _+m x y=_ at h
      change (N x∪N y)ᶜ.card=8
      rw [card_compl,order]; omega
    have zb : z∈B := mem_compl.mpr fun zw => (mem_union.mp zw).elim
      (fun e => mem_compl.mp (excludes x hx e) hz) (fun e => mem_compl.mp (excludes y hy e) hz)
    have smallRow : N v⊆B.erase z := by
      intro u vu
      refine mem_erase.mpr ⟨fun e => missed (e ▸ vu),mem_compl.mpr ?_⟩
      intro h
      have adj := (G.mem_neighborFinset _ _).mp vu
      exact (mem_union.mp h).elim (fun ux => neighbor_independent G sat.prop x v u (mem_inter.mp vxy).1 ux adj)
        (fun uy => neighbor_independent G sat.prop y v u (mem_inter.mp vxy).2 uy adj)
    have lim := card_le_card smallRow
    rw [card_erase_of_mem zb,b8] at lim
    change (G.neighborFinset v).card≤7 at lim
    rw [G.card_neighborFinset_eq_degree] at lim
    have := outside v vf
    omega
  rcases short with h|h|h
  · exact impossible a b c ha hb hc h eqF
  · apply impossible a c b ha hc hb h
    rw [eqF]; ext; simp only [I,mem_inter]; tauto
  · apply impossible b c a hb hc ha h
    rw [eqF]; ext; simp only [I,mem_inter]; tauto

/-- Four or more distinct neighbourhoods among the five degree-nine vertices
force a cut losing at most seventeen undirected edges. -/
theorem four_types_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (types : 4≤((univ.filter fun x => G.degree x=9).image (fun x => G.neighborFinset x)).card) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let U := A.image (fun x => G.neighborFinset x)
  change 4≤U.card at types
  obtain ⟨S,hs⟩ := card_pos.mp (show 0<U.card by omega)
  have three : 3≤(U.erase S).card := by rw [card_erase_of_mem hs]; omega
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq three
  obtain ⟨R,P,Q,rp,rq,pq,rfl⟩ := card_eq_three.mp sz
  have r := mem_erase.mp (sub (show R∈({R,P,Q} : Finset (Finset V)) by simp))
  have p := mem_erase.mp (sub (show P∈({R,P,Q} : Finset (Finset V)) by simp))
  have q := mem_erase.mp (sub (show Q∈({R,P,Q} : Finset (Finset V)) by simp))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp r.2
  obtain ⟨c,hc,rfl⟩ := mem_image.mp p.2
  obtain ⟨d,hd,rfl⟩ := mem_image.mp q.2
  exact four_roots G sat order mass cap fiveHigh bad a ha b hb c hc d hd
    (Ne.symm r.1) (Ne.symm p.1) (Ne.symm q.1) rp rq pq

#print axioms four_types_cut

/-- Two forbidden cross edges inside the third neighbourhood exhaust the
missing edges of the four-by-four bipartite graph. -/
private theorem full_rows (P Q T : Finset V) (ind : Independent G T)
    (p4 : P.card=4) (q4 : Q.card=4) (two : (P∩T).card=2) (pos : 0<(Q∩T).card)
    (dense : 14≤∑ x∈P,(G.neighborFinset x∩Q).card) (u : V) (up : u∈P) (ut : u∉T) :
    Q⊆G.neighborFinset u := by
  classical
  let row (x : V) := (G.neighborFinset x∩Q).card
  let miss (x : V) := 4-row x
  have capRow (x) : row x≤4 := (card_le_card inter_subset_right).trans_eq q4
  have eq := sum_congr (s₁:=P) rfl fun x _ => Nat.sub_add_cancel (capRow x)
  change (∑ x∈P,(miss x+row x))=∑ _∈P,4 at eq
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,p4] at eq
  change 14≤∑ x∈P,row x at dense
  obtain ⟨v,vq⟩ := card_pos.mp pos
  have missingOne (x) (hx : x∈P∩T) : 1≤miss x := by
    have sub : G.neighborFinset x∩Q⊆Q.erase v := by
      intro y hy
      refine mem_erase.mpr ⟨?_,(mem_inter.mp hy).2⟩
      rintro rfl
      exact ind x (mem_inter.mp hx).2 y (mem_inter.mp vq).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have e := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mp vq).1,q4] at e
    change row x≤3 at e
    dsimp [miss]; omega
  have sum := sum_le_sum missingOne
  rw [sum_const,Nat.nsmul_eq_mul,two] at sum
  have sub : P∩T⊆P.erase u := fun x hx => mem_erase.mpr
    ⟨fun h => ut (h ▸ (mem_inter.mp hx).2),(mem_inter.mp hx).1⟩
  have rest := sum_le_sum_of_subset (f:=miss) sub
  have erase := sum_erase_add P miss up
  have satRow : miss u=0 := by omega
  have card : row u=4 := by have := capRow u; dsimp [miss] at satRow; omega
  have full : G.neighborFinset u∩Q=Q := eq_of_subset_of_card_le inter_subset_right (by change Q.card≤row u; omega)
  exact fun x hx => (mem_inter.mp (full ▸ hx)).1

set_option maxHeartbeats 1800000 in
private theorem repeated_root (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N (x : V) := G.neighborFinset x
    ∀ a∈A,∀ b∈A,∀ c∈A,N a≠N b → N a≠N c → N b≠N c →
      3≤(A.filter fun x => N x=N a).card → False := by
  classical
  intro A N a ha b hb c hc ab ac bc heavy
  let C (x : V) := A.filter fun y => N y=N x
  let S := N a
  let R := N b
  let T := N c
  let W := (S∪R)∪T
  let p := (S∩R).card
  let q := (S∩T).card
  let r := (R∩T).card
  let t := ((S∩R)∩T).card
  change 3≤(C a).card at heavy
  have geom := (FiveHigh86.remaining_intersections G sat order mass cap fiveHigh bad).2.2
    a ha b hb c hc ab ac bc
  have cardW : W.card=16 := geom.1
  have shape : Shape p q r t := geom.2.2
  have cost : (p-t)*(4+(C c).card-p)+(q-t)*(4+(C b).card-q)+(r-t)*(4+(C a).card-r)+t*(13+t-(p+q+r))≤9 := by
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,cost⟩,_⟩ :=
      FiveHigh86.triple_budget G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc
    exact cost
  have sizes : p=5 ∧ q=5 ∧ r=4 ∧ t=3 := by
    rcases shape with ⟨ht,h|h|h⟩|⟨ht,h⟩ <;> obtain ⟨hp,hq,hr⟩ := h <;>
      rw [hp,hq,hr,ht] at cost <;> norm_num at cost <;> omega
  have deg (x) (hx : x∈A) : G.degree x=9 := (mem_filter.mp hx).2
  have da := deg a ha
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have force (b c : V) (hb : b∈A) (_hc : c∈A)
      (ab5 : (S∩N b).card=5) (ac5 : (S∩N c).card=5) (bc4 : (N b∩N c).card=4)
      (trip : ((S∩N b)∩N c).card=3) (u : V) (us : u∈S) (ub : u∉N b) (uc : u∉N c) :
      N b \ S⊆N u := by
    let P := S \ N b
    let Q := N b \ S
    have ba : (N b∩S).card=5 := by rwa [inter_comm]
    obtain ⟨q4,p4,dense⟩ := FiveHigh86.exclusive_edges G sat order mass cap fiveHigh bad b a (deg b hb) da ba
    have first := card_sdiff_add_card_inter (S∩N c) (N b)
    have second := card_sdiff_add_card_inter (N b∩N c) S
    have eq₁ : (S∩N c) \ N b=P∩N c := by
      ext; simp only [P,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have eq₂ : (N b∩N c) \ S=Q∩N c := by
      ext; simp only [Q,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have eq₃ : (S∩N c)∩N b=(S∩N b)∩N c := by
      ext; simp only [mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have eq₄ : (N b∩N c)∩S=(S∩N b)∩N c := by
      ext; simp only [mem_inter]
      exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
    rw [eq₁,eq₃,trip,ac5] at first
    rw [eq₂,eq₄,trip,bc4] at second
    exact full_rows G P Q (N c) (fun x hx y hy => neighbor_independent G sat.prop c x y hx hy)
      p4 q4 (by omega) (by omega) dense u (mem_sdiff.mpr ⟨us,ub⟩) uc
  have interSize := card_union_add_card_inter (S∩R) (S∩T)
  have common : (S∩R)∩(S∩T)=(S∩R)∩T := by
    ext; simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨h.1.1,h.2⟩⟩⟩
  rw [common] at interSize
  change _+t=p+q at interSize
  have outside := card_sdiff_add_card_inter S (R∪T)
  rw [inter_union_distrib_left] at outside
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<(S \ (R∪T)).card by omega)
  obtain ⟨us,un⟩ := mem_sdiff.mp hu
  have ub : u∉R := fun h => un (mem_union_left T h)
  have uc : u∉T := fun h => un (mem_union_right R h)
  have f1 := force b c hb hc sizes.1 sizes.2.1 sizes.2.2.1 sizes.2.2.2 u us ub uc
  have f2 := force c b hc hb sizes.2.1 sizes.1 (by rw [inter_comm]; exact sizes.2.2.1)
    (by have eq : (S∩T)∩R=(S∩R)∩T := by
          ext; simp only [mem_inter]
          exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
        rw [eq]; exact sizes.2.2.2) u us uc ub
  let X := W \ S
  have xs : S⊆W := subset_trans subset_union_left subset_union_left
  have x7 : X.card=7 := by change (W \ S).card=7; rw [card_sdiff_of_subset xs,cardW,nine]
  have allX : X⊆N u := by
    intro y hy
    obtain ⟨yw,ys⟩ := mem_sdiff.mp hy
    rcases mem_union.mp yw with h|yc
    · exact f1 (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left ys,ys⟩)
    · exact f2 (mem_sdiff.mpr ⟨yc,ys⟩)
  have twins : C a⊆N u := by
    intro y hy
    have member : u∈N y := (mem_filter.mp hy).2 ▸ us
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp member).symm
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have outW (x) (hx : x∈A) : x∉W := by
    intro hw
    rcases mem_union.mp hw with h|h
    · rcases mem_union.mp h with h|h
      · exact ia a ha x hx ((G.mem_neighborFinset _ _).mp h)
      · exact ia b hb x hx ((G.mem_neighborFinset _ _).mp h)
    · exact ia c hc x hx ((G.mem_neighborFinset _ _).mp h)
  have dis : Disjoint X (C a) := disjoint_left.mpr fun x hx h => outW x (mem_filter.mp h).1 (mem_sdiff.mp hx).1
  have count := card_le_card (union_subset allX twins)
  rw [card_union_of_disjoint dis,x7] at count
  change 7+(C a).card≤(G.neighborFinset u).card at count
  rw [G.card_neighborFinset_eq_degree] at count
  have := cap u
  omega

/-- Under a failed seventeen-edge cut the high vertices form exactly two
neighbourhood classes, of sizes three and two. -/
theorem two_classes (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let N (x : V) := G.neighborFinset x
    let C (a : V) := A.filter fun b => N b=N a
    ∃ a∈A, ∃ b∈A, N a≠N b ∧ (C a).card=3 ∧ (C b).card=2 ∧
      (∀ x∈A, N x=N a ∨ N x=N b) ∧ ((N a∩N b).card=4 ∨ (N a∩N b).card=5) := by
  classical
  intro A N C
  change A.card=5 at fiveHigh
  have deg (a) (ha : a∈A) : G.degree a=9 := (mem_filter.mp ha).2
  have capC (a) (ha : a∈A) : (C a).card≤3 := by
    by_contra! big
    have sub : C a ⊆ univ.filter (fun b => G.neighborFinset b=G.neighborFinset a) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    exact bad (four_common_nines_cut G sat.prop order (by omega) a (deg a ha) ((show 4≤(C a).card by omega).trans (card_le_card sub)))
  have first : ∃ a∈A,∃ b∈A,N a≠N b ∧ ∀ x∈A,N x=N a ∨ N x=N b := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
    have diff : ∃ b∈A,N a≠N b := by
      by_contra! all
      have eq : C a=A := filter_true_of_mem fun x hx => (all x hx).symm
      have h := capC a ha; rw [eq] at h; omega
    obtain ⟨b,hb,ab⟩ := diff
    refine ⟨a,ha,b,hb,ab,?_⟩
    intro c hc
    by_contra! missing
    obtain ⟨ca,cb⟩ := missing
    have ac := Ne.symm ca
    have bc := Ne.symm cb
    have unionEq : (C a∪C b)∪C c=A := by
      apply Subset.antisymm (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
      intro x hx
      by_cases ax : N a=N x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,ax.symm⟩))
      by_cases bx : N b=N x
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,bx.symm⟩))
      by_cases cx : N c=N x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,cx.symm⟩)
      exact (four_roots G sat order mass cap fiveHigh bad a ha b hb c hc x hx ab ac ax bc bx cx).elim
    have count := card_union_le (C a∪C b) (C c)
    rw [unionEq,fiveHigh] at count
    have bound := card_union_le (C a) (C b)
    have single := (FiveHigh86.triple_intersections G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc).1
    change ((C a).card=1 ∧ (C b).card=1) ∨ ((C a).card=1 ∧ (C c).card=1) ∨
      ((C b).card=1 ∧ (C c).card=1) at single
    have big : 3≤(C a).card ∨ 3≤(C b).card ∨ 3≤(C c).card := by omega
    rcases big with h|h|h
    · exact repeated_root G sat order mass cap fiveHigh bad a ha b hb c hc ab ac bc h
    · exact repeated_root G sat order mass cap fiveHigh bad b hb a ha c hc ab.symm bc ac h
    · exact repeated_root G sat order mass cap fiveHigh bad c hc a ha b hb ac.symm bc.symm ab h
  obtain ⟨a,ha,b,hb,ne,cover⟩ := first
  have di : Disjoint (C a) (C b) := disjoint_left.mpr fun x xa xb => ne ((mem_filter.mp xa).2.symm.trans (mem_filter.mp xb).2)
  have unionEq : C a∪C b=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have cardSum := card_union_of_disjoint di
  rw [unionEq,fiveHigh] at cardSum
  have ca := capC a ha; have cb := capC b hb
  have range' := (FiveHigh86.remaining_intersections G sat order mass cap fiveHigh bad).2.1 a ha b hb ne
  by_cases size : (C a).card=3
  · exact ⟨a,ha,b,hb,ne,size,by omega,cover,range'⟩
  · refine ⟨b,hb,a,ha,ne.symm,by omega,by omega,fun x hx => (cover x hx).symm,?_⟩
    rw [inter_comm]; exact range'

#print axioms two_classes

/-- Three or more high neighbourhood types imply the target cut at 86 edges. -/
theorem three_types_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (types : 3≤((univ.filter fun x => G.degree x=9).image (fun x => G.neighborFinset x)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  obtain ⟨a,_,b,_,ne,_,_,cover,_⟩ := two_classes G sat order mass cap fiveHigh bad
  have sub : A.image N ⊆ {N a,N b} := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    simpa only [mem_insert,mem_singleton] using cover x hx
  have e := card_le_card sub
  rw [card_pair ne] at e
  change 3≤(A.image N).card at types; omega

#print axioms three_types_cut

/-- Package the two classes in the existing block-colouring representation.
Every colouring score in this representation must exceed the target in an obstruction. -/
theorem block_obstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (fiveHigh : (univ.filter fun x => G.degree x=9).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ B : FiveHighParts V, B.Valid G ∧ ∀ f q u v k,34<B.score G f q u v k := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N (x : V) := G.neighborFinset x
  let C (a : V) := A.filter fun b => N b=N a
  obtain ⟨a,ha,b,hb,ne,three,two,cover,overlap⟩ := two_classes G sat order mass cap fiveHigh bad
  let B : FiveHighParts V := ⟨N a,N b,C a,C b⟩
  have eq : B.A=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have valid : B.Valid G := by
    refine ⟨(fun x hx y hy => neighbor_independent G sat.prop a x y hx hy),
    (fun x hx y hy => neighbor_independent G sat.prop b x y hx hy),?_,?_,(fun x hx => (mem_filter.mp hx).2),
    (fun x hx => (mem_filter.mp hx).2),three,two,?_,?_,overlap,eq⟩
    · rw [eq]; exact Finset.disjoint_left.mpr fun x h hx => (mem_union.mp h).elim
        (fun s => ia a ha x hx ((G.mem_neighborFinset _ _).mp s)) (fun r => ia b hb x hx ((G.mem_neighborFinset _ _).mp r))
    · exact Finset.disjoint_left.mpr fun x hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    · exact (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
    · exact (G.card_neighborFinset_eq_degree b).trans (mem_filter.mp hb).2

  refine ⟨B,valid,?_⟩
  intro f q u v k
  obtain ⟨color,eq⟩ := B.realize G valid f q u v k
  by_contra! small
  exact bad ⟨color,eq.trans_le small⟩

#print axioms block_obstruction

end Erdos23AdjacentNine.FourTypes86
