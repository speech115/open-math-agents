import ExchangeTwins85

/-! Saturation rules out a full replacement for a unique five-neighbour. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.LowExchange85
open private N S symN totalDeficit singleton_profile clean_repeats from Deficit85
open private Independent mask independent_zero volume_union volume_peel neighbor_independent from AdjacentNine
open private meets_four from FourSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A full replacement for a five gives the seventeen-edge cut, independently
of the degrees of the vertices outside the exchange. -/
theorem full_replacement_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x p z : V) (dx : G.degree x=8) (dp : G.degree p=5) (dz : G.degree z=8)
    (px : p∈G.neighborFinset x) (pz : G.Adj p z)
    (clean : ∀ v∈(G.neighborFinset x).erase p,G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let D := A∪{z}
  let T := univ.filter fun v => N G v=insert z (A.erase p)
  let F := insert x T
  let J := Dᶜ\F
  let W := N G p∩J
  let Z := N G z∩J
  let H := J\(W∪Z)
  let B := J\Z
  let c := fun v => 2*(N G v∩D).card-G.degree v
  obtain ⟨_,jc,total,wcost,_,_,wc,zc,volume,balance,_⟩ :=
    ExchangeTwins85.exchange_pair_budget_85 G sat.prop order mass x p z dx dp dz px pz clean common pair bad
  change J.card=10 at jc; change W.card=3 at wc; change Z.card=5 at zc
  change (∑ v∈J,c v)=9 at total; change 3≤∑ v∈W,c v at wcost
  change (∑ v∈J,(mask G J v).card)=34 at volume
  change ∀ v∈J,2*(mask G J v).card+c v=G.degree v at balance
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun v vw vz => neighbor_independent G sat.prop v p z
    (symN G (mem_inter.mp vw).1) (symN G (mem_inter.mp vz).1) pz
  have hc : H.card=2 := by
    rw [show H=J\(W∪Z) from rfl,card_sdiff_of_subset (union_subset ws zs),card_union_of_disjoint wz,jc,wc,zc]
  have pd : p∈D := mem_union_left _ px
  have rowF (v) (vf : v∈F) : N G v⊆D := by
    rcases mem_insert.mp vf with rfl|vt
    · exact subset_union_left
    rw [show N G v=insert z (A.erase p) from (mem_filter.mp vt).2]
    exact insert_subset (mem_union_right _ (mem_singleton_self _)) ((erase_subset _ _).trans subset_union_left)
  have hits (h) (hm : h∈H) : 1≤(mask G W h).card := by
    obtain ⟨hj,no⟩ := mem_sdiff.mp hm
    have hd := mem_compl.mp (mem_sdiff.mp hj).1
    have hp : h∉N G p := fun m => no (mem_union_left _ (mem_inter.mpr ⟨m,hj⟩))
    have hz : h∉N G z := fun m => no (mem_union_right _ (mem_inter.mpr ⟨m,hj⟩))
    obtain ⟨y,ym⟩ := card_pos.mp (meets_four G sat p h (fun e => hd (e ▸ pd)) hp)
    obtain ⟨yh,yp⟩ := mem_inter.mp ym
    have yd : y∉D := by
      intro m
      rcases mem_union.mp m with ya|yz
      · exact neighbor_independent G sat.prop x p y px ya ((G.mem_neighborFinset _ _).mp yp)
      · exact hz (mem_singleton.mp yz ▸ symN G yh)
    have yf : y∉F := fun m => hd (rowF y m (symN G yh))
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨yh,mem_inter.mpr ⟨yp,mem_sdiff.mpr ⟨mem_compl.mpr yd,yf⟩⟩⟩⟩
  have cover : W∪H=B := by
    ext v; constructor
    · intro vm
      rcases mem_union.mp vm with vw|vh
      · exact mem_sdiff.mpr ⟨ws vw,fun vz => Finset.disjoint_left.mp wz vw vz⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp vh).1,fun vz => (mem_sdiff.mp vh).2 (mem_union_right _ vz)⟩
    · intro vm; by_cases vw : v∈W
      · exact mem_union_left _ vw
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp vm).1,fun w => (mem_union.mp w).elim vw (mem_sdiff.mp vm).2⟩)
  have wh : Disjoint W H := Finset.disjoint_left.mpr fun v vw vh => (mem_sdiff.mp vh).2 (mem_union_left _ vw)
  have min := sum_le_sum hits
  rw [sum_const,Nat.nsmul_eq_mul,hc] at min
  have internal := volume_union G W H wh
  rw [cover] at internal
  have iz : Independent G Z := fun v vm w wm => neighbor_independent G sat.prop z v w
    (mem_inter.mp vm).1 (mem_inter.mp wm).1
  have peel := volume_peel G B Z sdiff_disjoint
  rw [show B∪Z=J from sdiff_union_of_subset zs,volume,independent_zero G Z iz,add_zero] at peel
  have allCosts := sum_le_sum_of_subset_of_nonneg (f:=c) (union_subset ws zs) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union wz,total] at allCosts
  have pNot : p∉Z := fun m => mem_compl.mp (mem_sdiff.mp (zs m)).1 pd
  have deficits := sum_le_sum_of_subset_of_nonneg (f:=fun v => 8-G.degree v)
    (show insert p Z⊆univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert pNot,dp,totalDeficit G order mass cap] at deficits
  have degreeSum := sum_congr (s₁:=Z) rfl (fun v _ => Nat.sub_add_cancel (cap v))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,zc] at degreeSum
  have zBalance := sum_congr (s₁:=Z) rfl (fun v vm => balance v (zs vm))
  rw [sum_add_distrib,←mul_sum] at zBalance
  omega

#print axioms full_replacement_cut_85

/-- A degree-eight singleton meeting just one deficient vertex exchanges
to another deficient vertex whenever the minimum degree is at least five. -/
theorem deficient_replacement_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (x p : V) (dx : G.degree x=8) (dp : 5≤G.degree p) (px : p∈G.neighborFinset x)
    (clean : ∀ v∈(G.neighborFinset x).erase p,G.degree v=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ z,G.degree z<8 ∧ G.Adj p z ∧ G.neighborFinset z∩G.neighborFinset x={p} ∧
      G.degree p+G.degree z≤13 ∧
      2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card := by
  classical
  obtain ⟨z,pz,common,total,pair⟩ :=
    Deficit85.exchange_obstruction_85 G sat order mass cap dx px clean unique bad
  refine ⟨z,?_,pz,common,total,pair⟩
  by_contra no
  have cz := cap z
  have dz : G.degree z=8 := by omega
  exact bad (full_replacement_cut_85 G sat order mass cap x p z dx (by omega) dz px pz clean common pair)

#print axioms deficient_replacement_85

open private sameSize from Deficit85
open private mask_add FiveHighParts.induced_volume from AdjacentNine

private theorem exchange_slots (P B : Finset V) (p q : V) (adj : G.Adj p q)
    (single : p∈S G) (off : p∉B) (bs : B⊆S G) (bn : B⊆N G q)
    (roots : ∀ x∈P,x∈S G ∧ p∈N G x ∧ q∉N G x)
    (pairs : ∀ x∈P,2≤(univ.filter fun v => N G v=insert q ((N G x).erase p)).card) :
    2*P.card+B.card+1≤G.degree q := by
  classical
  let T (x : V) := univ.filter fun v => N G v=insert q ((N G x).erase p)
  have dis : (↑P : Set V).PairwiseDisjoint T := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro v vx vy
    have eq := (mem_filter.mp vx).2.symm.trans (mem_filter.mp vy).2
    change insert q ((N G x).erase p)=insert q ((N G y).erase p) at eq
    have back := congrArg (fun A : Finset V => insert p (A.erase q)) eq
    have restore (u) (hu : u∈P) : (insert q ((N G u).erase p)).erase q=(N G u).erase p :=
      erase_insert (fun h => (roots u hu).2.2 (mem_of_mem_erase h))
    simp only [restore x hx,restore y hy,insert_erase (roots x hx).2.1,insert_erase (roots y hy).2.1] at back
    exact ne ((mem_filter.mp (roots y hy).1).2 x back)
  have sub : P.biUnion T⊆N G q := by
    intro v m
    obtain ⟨x,_,vx⟩ := mem_biUnion.mp m
    exact symN G ((mem_filter.mp vx).2.symm ▸ mem_insert_self _ _)
  have nonsingle : Disjoint (P.biUnion T) (insert p B) := by
    apply Finset.disjoint_left.mpr
    intro v vm vb
    obtain ⟨x,xm,vx⟩ := mem_biUnion.mp vm
    have vs : v∈S G := (insert_subset single bs) vb
    have one : T x⊆{v} := fun y ym => mem_singleton.mpr ((mem_filter.mp vs).2 y
      ((mem_filter.mp ym).2.trans (mem_filter.mp vx).2.symm))
    have n := card_le_card one
    have m := pairs x xm
    change 2≤(T x).card at m
    rw [card_singleton] at n; omega
  have count := card_le_card (union_subset sub (insert_subset ((G.mem_neighborFinset _ _).mpr adj.symm) bn))
  rw [card_union_of_disjoint nonsingle,card_biUnion dis,card_insert_of_notMem off,G.card_neighborFinset_eq_degree] at count
  have two := sum_le_sum pairs
  change (∑ _∈P,2)≤∑ x∈P,(T x).card at two
  rw [sum_const,Nat.nsmul_eq_mul] at two; omega

/-- In the degree profile (5,6,7), an isolated vertex among the three
deficient vertices forces a degree-eight singleton adjacent to at least two
of them in any obstruction to a seventeen-edge cut. -/
theorem isolated_low_double_contact_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (u v t : V)
    (profile : (G.degree u=5 ∧ G.degree v=6 ∧ G.degree t=7) ∨
      (G.degree u=5 ∧ G.degree v=7 ∧ G.degree t=6) ∨ (G.degree u=6 ∧ G.degree v=7 ∧ G.degree t=5))
    (full : ∀ x,x≠u → x≠v → x≠t → G.degree x=8) (ut : ¬G.Adj u t) (vt : ¬G.Adj v t)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ x,G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      2≤(G.neighborFinset x∩{u,v,t}).card := by
  classical
  by_contra no
  let L : Finset V := {u,v,t}
  let U := S G\L
  have degs : G.degree u≠G.degree v ∧ G.degree u≠G.degree t ∧ G.degree v≠G.degree t ∧
      G.degree u+G.degree v≤13 ∧ (5≤G.degree u ∧ G.degree u<8) ∧
      (5≤G.degree v ∧ G.degree v<8) ∧ (5≤G.degree t ∧ G.degree t<8) := by
    rcases profile with h|h|h <;> omega
  have uv : u≠v := fun h => degs.1 (congrArg (fun w : V => G.degree w) h)
  have une : u≠t := fun h => degs.2.1 (congrArg (fun w : V => G.degree w) h)
  have vne : v≠t := fun h => degs.2.2.1 (congrArg (fun w : V => G.degree w) h)
  have lc : L.card=3 := by simp [L,uv,une,vne]
  have lo (x) (xm : x∈L) : 5≤G.degree x ∧ G.degree x<8 := by
    simp only [L,mem_insert,mem_singleton] at xm; rcases xm with rfl|rfl|rfl <;> omega
  have high (x) (h : x∉L) : G.degree x=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at h
    exact full x h.1 h.2.1 h.2.2
  have lone : L⊆S G := by
    intro x xm
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro y eq
    have d := sameSize G eq
    by_cases ym : y∈L
    · simp only [L,mem_insert,mem_singleton] at xm ym
      rcases xm with rfl|rfl|rfl <;> rcases ym with rfl|rfl|rfl <;> first | rfl | omega
    · have := high y ym; have := (lo x xm).2; omega
  have sc : U.card+3=(S G).card := by
    rw [show U.card=_ from card_sdiff_of_subset lone,←lc]; have := card_le_card lone; omega
  have ux (x) (xm : x∈U) := high x (mem_sdiff.mp xm).2
  have uniq (x) (xm : x∈U) : ∀ y,N G y=N G x → y=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have contact (x) (xm : x∈U) : (mask G L x).card=1 := by
    have upper : ¬2≤(mask G L x).card := fun h => no ⟨x,ux x xm,uniq x xm,h⟩
    have lower : (mask G L x).Nonempty := by
      by_contra empty
      exact clean_repeats G sat.prop order cap alpha x (ux x xm)
        (fun y h => high y (fun m => empty ⟨y,mem_inter.mpr ⟨h,m⟩⟩)) (mem_sdiff.mp xm).1
    have := card_pos.mpr lower; omega
  obtain ⟨six,paired⟩ := singleton_profile G order types
  have four : 4≤U.card := by
    by_contra! few
    have uc : U.card=3 := by omega
    have par := (paired (by omega)).2
    let f (x : V) := (N G x\S G).card/2
    have point (x) (xm : x∈U) : 2*f x+(mask G U x).card=7 := by
      have eq := mask_add G x U L (show Disjoint U L from sdiff_disjoint)
      rw [show U∪L=S G from sdiff_union_of_subset lone,contact x xm] at eq
      have part := card_sdiff_add_card_inter (N G x) (S G)
      rw [G.card_neighborFinset_eq_degree,ux x xm] at part
      change (N G x\S G).card+(mask G (S G) x).card=8 at part
      have := par x; dsimp only [f]; omega
    have total := sum_congr (s₁:=U) rfl point
    rw [sum_add_distrib,←mul_sum,sum_const,Nat.nsmul_eq_mul,uc] at total
    have parity := FiveHighParts.induced_volume G U
    change (∑ x∈U,(mask G U x).card)=2*_ at parity
    omega
  have swap (x p : V) (xm : x∈U) (pm : p∈L) (px : p∈N G x) :
      ∃ z∈L,G.Adj p z ∧ 2≤(univ.filter fun y => N G y=insert z ((N G x).erase p)).card := by
    have row : mask G L x={p} := by
      obtain ⟨w,eq⟩ := card_eq_one.mp (contact x xm)
      have h : p∈mask G L x := mem_inter.mpr ⟨px,pm⟩
      rw [eq,mem_singleton] at h; simpa [h] using eq
    have clean (y) (ym : y∈(N G x).erase p) := high y (fun yl =>
      (ne_of_mem_erase ym) (mem_singleton.mp (row ▸ (show y∈mask G L x from mem_inter.mpr ⟨mem_of_mem_erase ym,yl⟩))))
    obtain ⟨z,dz,adj,_,_,pair⟩ := deficient_replacement_85 G sat order mass cap x p (ux x xm) (lo p pm).1 px clean (uniq x xm) bad
    exact ⟨z,by by_contra off; have := high z off; omega,adj,pair⟩
  have um : u∈L := by simp [L]
  have vm : v∈L := by simp [L]
  have tm : t∈L := by simp [L]
  have noT (x) (xm : x∈U) : t∉N G x := by
    intro tx
    obtain ⟨z,zm,tz,_⟩ := swap x t xm tm tx
    simp only [L,mem_insert,mem_singleton] at zm
    rcases zm with rfl|rfl|rfl
    · exact ut tz.symm
    · exact vt tz.symm
    · exact tz.ne rfl
  let X := U∩N G u
  let Y := U∩N G v
  have cover : X∪Y=U := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x xm
    obtain ⟨p,pm⟩ := card_pos.mp (show 0<(mask G L x).card by rw [contact x xm]; decide)
    obtain ⟨px,pl⟩ := mem_inter.mp pm
    simp only [L,mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl|rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨xm,symN G px⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xm,symN G px⟩)
    · exact (noT x xm px).elim
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x xx xy
    have sub : ({u,v} : Finset V)⊆mask G L x := insert_subset (mem_inter.mpr ⟨symN G (mem_inter.mp xx).2,um⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G (mem_inter.mp xy).2,vm⟩))
    have h := card_le_card sub
    rw [card_pair uv,contact x (mem_inter.mp xx).1] at h; omega
  have size := card_union_of_disjoint dis
  rw [cover] at size
  have endpoint (p q : V) (labels : (p=u ∧ q=v) ∨ (p=v ∧ q=u)) (x) (xm : x∈U∩N G p) :
      G.Adj p q ∧ 2≤(univ.filter fun y => N G y=insert q ((N G x).erase p)).card := by
    have pm : p∈L := labels.elim (fun h => h.1 ▸ um) (fun h => h.1 ▸ vm)
    obtain ⟨z,zm,pz,pair⟩ := swap x p (mem_inter.mp xm).1 pm (symN G (mem_inter.mp xm).2)
    suffices z=q by simpa [←this] using And.intro pz pair
    simp only [L,mem_insert,mem_singleton] at zm
    rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases zm with rfl|rfl|rfl <;> first | rfl | exact (pz.ne rfl).elim | exact (ut pz).elim | exact (vt pz).elim
  have adj : G.Adj u v := by
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<U.card by omega)
    rw [←cover] at xm
    rcases mem_union.mp xm with m|m
    · exact (endpoint u v (Or.inl ⟨rfl,rfl⟩) x m).1
    · exact (endpoint v u (Or.inr ⟨rfl,rfl⟩) x m).1.symm
  have count (p q : V) (labels : (p=u ∧ q=v) ∨ (p=v ∧ q=u)) (pq : G.Adj p q) :
      2*(U∩N G p).card+(U∩N G q).card+1≤G.degree q := by
    have pm : p∈L := labels.elim (fun h => h.1 ▸ um) (fun h => h.1 ▸ vm)
    apply exchange_slots G _ _ p q pq (lone pm) (fun m => (mem_sdiff.mp (mem_inter.mp m).1).2 pm)
      (fun _ m => (mem_sdiff.mp (mem_inter.mp m).1).1) inter_subset_right
    · intro x xm
      have px := symN G (mem_inter.mp xm).2
      exact ⟨(mem_sdiff.mp (mem_inter.mp xm).1).1,px,fun qx => neighbor_independent G sat.prop x p q px qx pq⟩
    · intro x xm; exact (endpoint p q labels x xm).2
  have one := count u v (Or.inl ⟨rfl,rfl⟩) adj
  have two := count v u (Or.inr ⟨rfl,rfl⟩) adj.symm
  change 2*X.card+Y.card+1≤G.degree v at one
  change 2*Y.card+X.card+1≤G.degree u at two
  omega

#print axioms isolated_low_double_contact_85

end Erdos23AdjacentNine.LowExchange85
