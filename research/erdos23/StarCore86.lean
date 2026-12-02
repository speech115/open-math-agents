import ForkCore86

/-! Four explicit cuts exhaust the last four-edge core in the four-high case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.StarCore86
open private Independent mono mask neighbor_independent from AdjacentNine
open private four_edge_data from ForkCore86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- The eleven parts are the two exclusive four-sets split by adjacency to
-- the centre, the two high types, the two common-neighbour types, the
-- centre, and the two types of leaves. Every permitted pair is an upper
-- bound; whether a pair of exclusive vertices is an edge is immaterial.
private def allowed : Fin 11 → Fin 11 → Bool :=
  ![![false,false,true,true,true,false,false,false,true,false,false],
    ![false,false,true,true,true,false,false,false,false,true,false],
    ![true,true,false,false,false,true,false,false,true,false,false],
    ![true,true,false,false,false,true,false,false,false,false,true],
    ![true,true,false,false,false,false,true,true,false,false,false],
    ![false,false,true,true,false,false,true,true,false,false,false],
    ![false,false,false,false,true,true,false,false,true,false,false],
    ![false,false,false,false,true,true,false,false,false,true,true],
    ![true,false,true,false,false,false,true,false,false,true,true],
    ![false,true,false,false,false,false,false,true,true,false,false],
    ![false,false,false,true,false,false,false,true,true,false,false]]

private def palette : Fin 4 → Fin 11 → Bool :=
  ![![false,false,true,true,true,false,true,false,false,true,true],
    ![false,false,true,true,true,false,false,true,true,false,false],
    ![false,false,true,true,true,true,false,false,false,true,true],
    ![false,false,true,true,false,false,true,true,false,true,false]]

private def weights (s k p q r : ℕ) : Fin 11 → ℕ :=
  ![p,4-p,q,4-q,k,4-k,s,5-s,1,r,4-r]

private def coefficient : Bool → Bool → Bool → ℕ
  | true,true,true | true,false,false => 1
  | _,_,_ => 0

private def charge (w : Fin 11 → ℕ) (colour : Fin 11 → Bool) : ℕ :=
  ∑ i,w i*(∑ j,w j*(coefficient (allowed i j) (colour i) (colour j)))

/-- A partition identity and an adjacency upper bound suffice to lift a
colouring of the eleven parts to an actual cut. -/
private theorem lift_cut (B : Fin 11 → Finset V)
    (partition : ∀ f : V → ℕ,(∑ x,f x)=∑ i,∑ x∈B i,f x)
    (valid : ∀ i j,∀ x∈B i,∀ y∈B j,G.Adj x y → allowed i j=true)
    (colour : Fin 11 → Bool) :
    ∃ c : V → Bool,lossOn G univ c≤charge (fun i => (B i).card) colour := by
  classical
  have unique (x : V) : ∃! i,x∈B i := by
    have h := partition (fun y => if y=x then 1 else 0)
    simp only [sum_ite_eq',mem_univ,if_true] at h
    have size : (univ.filter (fun i => x∈B i)).card=1 := by simpa using h.symm
    obtain ⟨i,eq⟩ := card_eq_one.mp size
    have hi : i∈univ.filter (fun i => x∈B i) := by rw [eq]; simp
    refine ⟨i,(mem_filter.mp hi).2,fun j hj => ?_⟩
    have hj' : j∈univ.filter (fun i => x∈B i) := mem_filter.mpr ⟨mem_univ j,hj⟩
    rwa [eq,mem_singleton] at hj'
  let tag (x : V) := (unique x).choose
  have atTag (x) : x∈B (tag x) := (unique x).choose_spec.1
  have tagged {i x} (hx : x∈B i) : tag x=i := ((unique x).choose_spec.2 i hx).symm
  have count (f : Fin 11 → ℕ) : (∑ x,f (tag x))=∑ i,(B i).card*f i := by
    rw [partition]
    apply sum_congr rfl; intro i _
    rw [sum_congr rfl (fun x hx => congrArg f (tagged hx)),sum_const,Nat.nsmul_eq_mul]
  let hit (i j : Fin 11) : ℕ := coefficient (allowed i j) (colour i) (colour j)
  let c (x : V) := colour (tag x)
  have bound (x y) : mono G c x y≤hit (tag x) (tag y) := by
    by_cases h : G.Adj x y ∧ c x=c y
    · have good := valid _ _ x (atTag x) y (atTag y) h.1
      have h_right : colour (tag x)=colour (tag y) := h.2
      simp only [mono,h,hit,good,h_right]; cases colour (tag y) <;> decide
    · simp [mono,h]
  refine ⟨c,(sum_le_sum fun x _ => sum_le_sum fun y _ => bound x y).trans_eq ?_⟩
  change (∑ x,∑ y,hit (tag x) (tag y))=_
  rw [sum_congr rfl (fun x _ => count (hit (tag x)))]
  exact count (fun i => ∑ j,(B j).card*hit i j)

private def costs (s k p q r : ℕ) : Fin 4 → ℕ :=
  ![k*s+(4-k)*(5-s)+p+(4-r)*(4-q),k*(5-s)+(4-k)*s+q+r*(4-p),4*(4-k)+s+p+(4-r)*(4-q),4*k+(5-s)*r+p+(4-r)]

set_option maxHeartbeats 3000000 in
private theorem charge_eq (s k p q r : ℕ) (hp : p≤4) (hq : q≤4) (i : Fin 4) :
    charge (weights s k p q r) (palette i)=2*costs s k p q r i := by
  have ps : p+(4-p)=4 := by omega
  have qs : q+(4-q)=4 := by omega
  -- Each inner dot is one row of permitted monochromatic pairs.
  let dot (a b c d e f g h i j l : ℕ) :=
    p*a+((4-p)*b+(q*c+((4-q)*d+(k*e+((4-k)*f+(s*g+((5-s)*h+(1*i+(r*j+((4-r)*l))))))))))
  fin_cases i <;> simp only [charge,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  · change dot
      (dot 0 0 0 0 0 0 0 0 1 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 0 1)
      (dot 0 0 0 0 0 0 1 0 0 0 0) (dot 0 0 0 0 0 0 0 1 0 0 0)
      (dot 0 0 0 0 1 0 0 0 0 0 0) (dot 0 0 0 0 0 1 0 0 0 0 0)
      (dot 1 0 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 1 0 0 0 0 0 0 0) = 2*(k*s+(4-k)*(5-s)+p+(4-r)*(4-q))
    simp only [dot,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.zero_add,Nat.add_zero]
    simp only [Nat.two_mul,Nat.mul_add,Nat.mul_comm]; omega
  · change dot
      (dot 0 0 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 1 0)
      (dot 0 0 0 0 0 0 0 0 1 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 1 0 0 0) (dot 0 0 0 0 0 0 1 0 0 0 0)
      (dot 0 0 0 0 0 1 0 0 0 0 0) (dot 0 0 0 0 1 0 0 0 0 0 0)
      (dot 0 0 1 0 0 0 0 0 0 0 0) (dot 0 1 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 0 0 0 0) = 2*(k*(5-s)+(4-k)*s+q+r*(4-p))
    simp only [dot,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.zero_add,Nat.add_zero]
    simp only [Nat.two_mul,Nat.mul_add,Nat.mul_comm]; omega
  · change dot
      (dot 0 0 0 0 0 0 0 0 1 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 1 0 0 0 0 0) (dot 0 0 0 0 0 1 0 0 0 0 1)
      (dot 0 0 0 0 0 0 0 0 0 0 0) (dot 0 0 1 1 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 0 1 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 1 0 0 0 0 0 1 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 1 0 0 0 0 0 0 0) = 2*(4*(4-k)+s+p+(4-r)*(4-q))
    simp only [dot,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.zero_add,Nat.add_zero]
    calc _ = 2*((q+(4-q))*(4-k)+s+p+(4-r)*(4-q)) := by
           simp only [Nat.two_mul,Nat.mul_add,Nat.mul_comm]; omega
         _ = _ := by rw [qs]
  · change dot
      (dot 0 0 0 0 1 0 0 0 1 0 0) (dot 0 0 0 0 1 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 1 1 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 0 0)
      (dot 0 0 0 0 0 0 0 0 0 0 0) (dot 0 0 0 0 0 0 0 0 0 1 0)
      (dot 1 0 0 0 0 0 0 0 0 0 1) (dot 0 0 0 0 0 0 0 1 0 0 0)
      (dot 0 0 0 0 0 0 0 0 1 0 0) = 2*(4*k+(5-s)*r+p+(4-r))
    simp only [dot,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.zero_add,Nat.add_zero]
    calc _ = 2*((p+(4-p))*k+(5-s)*r+p+(4-r)) := by
           simp only [Nat.two_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm]; omega
         _ = _ := by rw [ps]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem certificate : ∀ (s : Fin 2) (k p q r : Fin 5),
    ∃ i : Fin 4,costs (s.val+1) k.val p.val q.val r.val i≤17 := by decide

set_option maxHeartbeats 6000000 in
/-- Every four-edge core in the four-high, 86-edge case admits the target cut. -/
theorem four_edge_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=4 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A S R K t edges
  by_contra bad
  obtain ⟨u,uk,du⟩ := ForkCore86.star_at_four G sat order mass cap four bad a b da db five edges
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let Z := (S∪R)ᶜ
  let U := G.neighborFinset u∩P
  let W := G.neighborFinset u∩Q
  let H := A.filter fun x => G.neighborFinset x=S
  let C := G.neighborFinset u∩F
  let L := K.erase u
  let X := L.filter fun x => (G.neighborFinset x∩P).Nonempty
  let B : Fin 11 → Finset V := ![U,P \ U,W,Q \ W,H,A \ H,C,F \ C,{u},X,L \ X]
  obtain ⟨types,_,_,isS,_,_,k5,splitZ,ka,p4,q4,_⟩ :=
    four_edge_data G sat order mass cap four bad a b da db five edges
  change K.card=5 at k5
  change A.card=4 at four
  change F.card=5 at five
  change P.card=4 at p4
  change Q.card=4 at q4
  change K∪A=Z at splitZ
  change Disjoint K A at ka
  have isR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  obtain ⟨s1,s2,_,rows⟩ := ForkCore86.star_rows G sat order mass cap four bad a b da db five edges u uk du
  change 1≤C.card at s1
  change C.card≤2 at s2
  have us : U⊆P := inter_subset_right
  have ws : W⊆Q := inter_subset_right
  have hs : H⊆A := filter_subset _ _
  have cs : C⊆F := inter_subset_right
  have xs : X⊆L := filter_subset _ _
  have l4 : L.card=4 := by change (K.erase u).card=4; rw [card_erase_of_mem uk,k5]
  have capK : H.card≤4 := (card_le_card hs).trans_eq four
  have capP : U.card≤4 := (card_le_card us).trans_eq p4
  have capQ : W.card≤4 := (card_le_card ws).trans_eq q4
  have capR : X.card≤4 := (card_le_card xs).trans_eq l4
  have sz (i : Fin 11) : (B i).card=weights C.card H.card U.card W.card X.card i := by
    fin_cases i
    · rfl
    · change (P \ U).card=4-U.card; rw [card_sdiff_of_subset us,p4]
    · rfl
    · change (Q \ W).card=4-W.card; rw [card_sdiff_of_subset ws,q4]
    · rfl
    · change (A \ H).card=4-H.card; rw [card_sdiff_of_subset hs,four]
    · rfl
    · change (F \ C).card=5-C.card; rw [card_sdiff_of_subset cs,five]
    · exact card_singleton u
    · rfl
    · change (L \ X).card=4-X.card; rw [card_sdiff_of_subset xs,l4]
  have stack (f : V → ℕ) {J T : Finset V} (sub : J⊆T) :
      (∑ x∈T,f x)=(∑ x∈J,f x)+∑ x∈T \ J,f x := by
    have dis : Disjoint J (T \ J) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    rw [←sum_union dis,union_sdiff_of_subset sub]
  have pF : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have sq : S∪Q=S∪R := by ext; simp only [Q,mem_union,mem_sdiff]; tauto
  have dsq : Disjoint S Q := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have dfp : Disjoint F P := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have partition (f : V → ℕ) : (∑ x,f x)=∑ i,∑ x∈B i,f x := by
    have base := sum_add_sum_compl (S∪R) f
    change (∑ x∈S∪R,f x)+(∑ x∈Z,f x)=_ at base
    rw [←splitZ,sum_union ka,←sq,sum_union dsq,←pF,sum_union dfp] at base
    have lift := sum_erase_add K f uk
    change (∑ x∈L,f x)+f u=∑ x∈K,f x at lift
    rw [←lift,stack f xs,stack f cs,stack f hs,stack f us,stack f ws] at base
    simp only [B,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,Finset.sum_singleton,add_zero]
    omega
  have lmem {x} (xl : x∈L) : x∈K := (mem_erase.mp xl).2
  have fsub {y} (fy : y∈F) : y∈S∪R := mem_union_left R (mem_inter.mp fy).1
  have knot {x} (xk : x∈K) : x∉S∪R := mem_compl.mp (mem_sdiff.mp xk).1
  have ano {x} (xa : x∈A) : x∉S∪R := mem_compl.mp (show x∈Z from splitZ ▸ mem_union_right K xa)
  have hrow {x} (xh : x∈H) : G.neighborFinset x=S := (mem_filter.mp xh).2
  have jrow {x} (xj : x∈A \ H) : G.neighborFinset x=R :=
    (types x (mem_sdiff.mp xj).1).resolve_left (fun eq => (mem_sdiff.mp xj).2 (mem_filter.mpr ⟨(mem_sdiff.mp xj).1,eq⟩))
  have leafP {x} (xx : x∈X) : G.neighborFinset x∩Q=∅ :=
    ((rows x (xs xx)).2.2.resolve_right (fun h => (mem_filter.mp xx).2.ne_empty h.1)).2
  have leafQ {x} (xy : x∈L \ X) : G.neighborFinset x∩P=∅ :=
    ((rows x (mem_sdiff.mp xy).1).2.2.resolve_left (fun h => (mem_sdiff.mp xy).2 (mem_filter.mpr ⟨(mem_sdiff.mp xy).1,h.1⟩))).1
  have avoid {x y : V} {T : Finset V} (h : G.neighborFinset x∩T=∅) (yt : y∈T) (xy : G.Adj x y) : False := by
    have hm := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yt⟩
    rw [h] at hm; exact notMem_empty y hm
  have avoidCentreSide {x y : V} {T : Finset V} (xl : x∈L) (yu : y∈G.neighborFinset u∩T) (xy : G.Adj x y) : False := by
    have eq := (rows x xl).1
    have xu : G.Adj x u := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show u∈G.neighborFinset x∩K by rw [eq]; simp)).1
    exact neighbor_independent G sat.prop u x y ((G.mem_neighborFinset _ _).mpr xu.symm) (mem_inter.mp yu).1 xy
  have leavesInd {x y} (xl : x∈L) (yl : y∈L) (xy : G.Adj x y) : False := by
    have hm := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,lmem yl⟩
    rw [(rows x xl).1,mem_singleton] at hm; exact (mem_erase.mp yl).1 hm
  have valid : ∀ i j,∀ x∈B i,∀ y∈B j,G.Adj x y → allowed i j=true := by
    intro i j x hx y hy xy
    fin_cases i <;> fin_cases j
    · exact (isS x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_sdiff.mp (mem_inter.mp hy).2).1 xy).elim
    · exact (isS x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 xy).elim
    · rfl
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(jrow hy)] at hz; exact ((mem_sdiff.mp (mem_inter.mp hx).2).2 hz).elim
    · exact (isS x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_inter.mp hy).2).1 xy).elim
    · exact (isS x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_sdiff.mp hy).1).1 xy).elim
    · rfl
    · exact (avoidCentreSide (xs hy) hx xy.symm).elim
    · exact (avoid (leafQ hy) (mem_inter.mp hx).2 xy.symm).elim
    · exact (isS y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 xy.symm).elim
    · exact (isS x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 xy).elim
    · rfl
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(jrow hy)] at hz; exact ((mem_sdiff.mp (mem_sdiff.mp hx).1).2 hz).elim
    · exact (isS x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_inter.mp (mem_inter.mp hy).2).1 xy).elim
    · exact (isS x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_inter.mp (mem_sdiff.mp hy).1).1 xy).elim
    · have eq : y=u := mem_singleton.mp hy
      subst y; exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(mem_sdiff.mp hx).1⟩)).elim
    · rfl
    · exact (avoid (leafQ hy) (mem_sdiff.mp hx).1 xy.symm).elim
    · rfl
    · rfl
    · exact (isR x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_sdiff.mp (mem_inter.mp hy).2).1 xy).elim
    · exact (isR x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 xy).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((mem_sdiff.mp (mem_inter.mp hx).2).2 hz).elim
    · rfl
    · exact (isR x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_inter.mp hy).2).2 xy).elim
    · exact (isR x (mem_sdiff.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_sdiff.mp hy).1).2 xy).elim
    · rfl
    · exact (avoid (leafP hy) (mem_inter.mp hx).2 xy.symm).elim
    · exact (avoidCentreSide (mem_sdiff.mp hy).1 hx xy.symm).elim
    · rfl
    · rfl
    · exact (isR y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 xy.symm).elim
    · exact (isR x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 xy).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((mem_sdiff.mp (mem_sdiff.mp hx).1).2 hz).elim
    · rfl
    · exact (isR x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_inter.mp (mem_inter.mp hy).2).2 xy).elim
    · exact (isR x (mem_sdiff.mp (mem_sdiff.mp hx).1).1 y (mem_inter.mp (mem_sdiff.mp hy).1).2 xy).elim
    · have eq : y=u := mem_singleton.mp hy
      subst y; exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(mem_sdiff.mp hx).1⟩)).elim
    · exact (avoid (leafP hy) (mem_sdiff.mp hx).1 xy.symm).elim
    · rfl
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((mem_sdiff.mp (mem_inter.mp hy).2).2 hz).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((mem_sdiff.mp (mem_sdiff.mp hy).1).2 hz).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((ano (hs hy)) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((ano (mem_sdiff.mp hy).1) (mem_union_left R hz)).elim
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((knot (mem_singleton.mp hy |>.symm ▸ uk)) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((knot (lmem (xs hy))) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(hrow hx)] at hz; exact ((knot (lmem (mem_sdiff.mp hy).1)) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((mem_sdiff.mp (mem_inter.mp hy).2).2 hz).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((mem_sdiff.mp (mem_sdiff.mp hy).1).2 hz).elim
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((ano (mem_sdiff.mp hx).1) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((ano (mem_sdiff.mp hy).1) (mem_union_right S hz)).elim
    · rfl
    · rfl
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((knot (mem_singleton.mp hy |>.symm ▸ uk)) (mem_union_right S hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((knot (lmem (xs hy))) (mem_union_right S hz)).elim
    · have hz := (G.mem_neighborFinset x y).mpr xy
      rw [(jrow hx)] at hz; exact ((knot (lmem (mem_sdiff.mp hy).1)) (mem_union_right S hz)).elim
    · exact (isS y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_inter.mp (mem_inter.mp hx).2).1 xy.symm).elim
    · exact (isS y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 x (mem_inter.mp (mem_inter.mp hx).2).1 xy.symm).elim
    · exact (isR y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_inter.mp (mem_inter.mp hx).2).2 xy.symm).elim
    · exact (isR y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 x (mem_inter.mp (mem_inter.mp hx).2).2 xy.symm).elim
    · rfl
    · rfl
    · exact (isS x (mem_inter.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_inter.mp hy).2).1 xy).elim
    · exact (isS x (mem_inter.mp (mem_inter.mp hx).2).1 y (mem_inter.mp (mem_sdiff.mp hy).1).1 xy).elim
    · rfl
    · exact (avoidCentreSide (xs hy) hx xy.symm).elim
    · exact (avoidCentreSide (mem_sdiff.mp hy).1 hx xy.symm).elim
    · exact (isS y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_inter.mp (mem_sdiff.mp hx).1).1 xy.symm).elim
    · exact (isS y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 x (mem_inter.mp (mem_sdiff.mp hx).1).1 xy.symm).elim
    · exact (isR y (mem_sdiff.mp (mem_inter.mp hy).2).1 x (mem_inter.mp (mem_sdiff.mp hx).1).2 xy.symm).elim
    · exact (isR y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 x (mem_inter.mp (mem_sdiff.mp hx).1).2 xy.symm).elim
    · rfl
    · rfl
    · exact (isS y (mem_inter.mp (mem_inter.mp hy).2).1 x (mem_inter.mp (mem_sdiff.mp hx).1).1 xy.symm).elim
    · exact (isS x (mem_inter.mp (mem_sdiff.mp hx).1).1 y (mem_inter.mp (mem_sdiff.mp hy).1).1 xy).elim
    · have eq : y=u := mem_singleton.mp hy
      subst y; exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(mem_sdiff.mp hx).1⟩)).elim
    · rfl
    · rfl
    · rfl
    · have eq : x=u := mem_singleton.mp hx
      subst x; exact ((mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp hy).1⟩)).elim
    · rfl
    · have eq : x=u := mem_singleton.mp hx
      subst x; exact ((mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp hy).1⟩)).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((knot (mem_singleton.mp hx |>.symm ▸ uk)) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(jrow hy)] at hz; exact ((knot (mem_singleton.mp hx |>.symm ▸ uk)) (mem_union_right S hz)).elim
    · rfl
    · have eq : x=u := mem_singleton.mp hx
      subst x; exact ((mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp hy).1⟩)).elim
    · exact (xy.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    · rfl
    · rfl
    · exact (avoidCentreSide (xs hx) hy xy).elim
    · rfl
    · exact (avoid (leafP hx) (mem_inter.mp hy).2 xy).elim
    · exact (avoid (leafP hx) (mem_sdiff.mp hy).1 xy).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((knot (lmem (xs hx))) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(jrow hy)] at hz; exact ((knot (lmem (xs hx))) (mem_union_right S hz)).elim
    · exact (avoidCentreSide (xs hx) hy xy).elim
    · rfl
    · rfl
    · exact (leavesInd (xs hx) (xs hy) xy).elim
    · exact (leavesInd (xs hx) (mem_sdiff.mp hy).1 xy).elim
    · exact (avoid (leafQ hx) (mem_inter.mp hy).2 xy).elim
    · exact (avoid (leafQ hx) (mem_sdiff.mp hy).1 xy).elim
    · exact (avoidCentreSide (mem_sdiff.mp hx).1 hy xy).elim
    · rfl
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(hrow hy)] at hz; exact ((knot (lmem (mem_sdiff.mp hx).1)) (mem_union_left R hz)).elim
    · have hz := (G.mem_neighborFinset y x).mpr xy.symm
      rw [(jrow hy)] at hz; exact ((knot (lmem (mem_sdiff.mp hx).1)) (mem_union_right S hz)).elim
    · exact (avoidCentreSide (mem_sdiff.mp hx).1 hy xy).elim
    · rfl
    · rfl
    · exact (leavesInd (xs hy) (mem_sdiff.mp hx).1 xy.symm).elim
    · exact (leavesInd (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 xy).elim

  let ss : Fin 2 := ⟨C.card-1,by omega⟩
  have es : ss.val+1=C.card := by change C.card-1+1=_; omega
  obtain ⟨i,hi⟩ := certificate ss ⟨H.card,by omega⟩ ⟨U.card,by omega⟩ ⟨W.card,by omega⟩ ⟨X.card,by omega⟩
  change costs (ss.val+1) H.card U.card W.card X.card i≤17 at hi; rw [es] at hi
  obtain ⟨c,hc⟩ := lift_cut G B partition valid (palette i)
  rw [show (fun i => (B i).card)=weights C.card H.card U.card W.card X.card from funext sz,
    charge_eq _ _ _ _ _ capP capQ] at hc
  exact bad ⟨c,by omega⟩

#print axioms four_edge_cut

/-- The five-vertex residual core in this case has exactly two or three edges. -/
theorem remaining_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    t=2 ∨ t=3 := by
  classical
  intro A S R K t
  have old := FourEdgeCore86.sparse_core_budget G sat order mass cap four bad a b da db five
  have lo : 2≤t := (Nat.le_add_right 2 _).trans old.1
  have hi : t≤4 := old.2
  have ne : t≠4 := fun eq => bad (four_edge_cut G sat order mass cap four a b da db five eq)
  omega

#print axioms remaining_edges

end Erdos23AdjacentNine.StarCore86
