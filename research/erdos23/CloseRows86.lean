import SixBlocks86

/-! Neighbourhoods of the remaining high vertices at a close pair in the 86-edge case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CloseRows86
open private Independent mask mask_add mask_disjoint internal_sum neighbor_independent independent_zero
  meet_one_side volume_union volume_peel FiveHighParts.induced_volume from AdjacentNine
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem rows_disjoint (ht : G.CliqueFree 3) (T : Finset V) {x y : V} (xy : G.Adj x y) :
    (mask G T x).card+(mask G T y).card≤T.card := by
  have h := card_le_card (show mask G T x∪mask G T y⊆T from union_subset inter_subset_right inter_subset_right)
  rwa [card_union_of_disjoint (mask_disjoint G ht T xy)] at h

private theorem not_seven (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) : (G.neighborFinset b∩G.neighborFinset a).card≠7 := by
  intro seven
  have diff : G.neighborFinset a≠G.neighborFinset b := by
    intro eq; rw [eq,inter_self,G.card_neighborFinset_eq_degree,db] at seven; omega
  obtain ⟨_,_,size,bound,_,floor,_⟩ := SevenPairs86.high_pair_balance_86 G ht order mass cap bad a b da db diff
  rw [seven] at size; rw [six] at floor
  have two : (G.neighborFinset b\G.neighborFinset a).card=2 := by omega
  rw [two] at bound floor; omega

/-- The other high vertices have zero, one, three or four neighbours in
the residual low set. At an eight-point overlap only zero, three and four occur. -/
theorem residual_high_rows (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let N (i : V) := G.neighborFinset i
    let W := N a∪N b
    let K := Aᶜ\W
    ∀ i∈A, let r := (N i∩K).card
           (N i∩W).card+r=9 ∧ (N i∩W=N i∩N a ∨ N i∩W=N i∩N b) ∧
           (r=0 ↔ N i=N a ∨ N i=N b) ∧ (r=0 ∨ r=1 ∨ r=3 ∨ r=4) ∧
           ((N a∩N b).card=8 → r=0 ∨ r=3 ∨ r=4) := by
  classical
  intro A N W K i hi r
  have deg (j) (hj : j∈A) : G.degree j=9 := (mem_filter.mp hj).2
  have sz (j) (d : G.degree j=9) : (N j).card=9 := (G.card_neighborFinset_eq_degree _).trans d
  have ia := (obstruction_profile G ht order cap bad).1
  have low (j) (d : G.degree j=9) : N j⊆Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia j (mem_filter.mpr ⟨mem_univ _,d⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (low a da) (low b db)
  have cov : W∪K=Aᶜ := union_sdiff_of_subset wl
  have dis : Disjoint W K := disjoint_left.mpr fun _ hw hk => (mem_sdiff.mp hk).2 hw
  have split := mask_add G i W K dis
  rw [cov,show mask G Aᶜ i=N i from inter_eq_left.mpr (low i (deg i hi)),sz i (deg i hi)] at split
  have sum : (N i∩W).card+r=9 := split.symm
  have comp := (SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a b da db close).1
  have side := meet_one_side G (N a) (N b) (N i) (fun x hx y hy => neighbor_independent G ht i x y hx hy) comp
  have eq (S : Finset V) (sw : S⊆W) (inc : N i∩W⊆S) : N i∩W=N i∩S :=
    Subset.antisymm (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,inc h⟩) (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,sw (mem_inter.mp h).2⟩)
  have choice := side.imp (eq _ subset_union_left) (eq _ subset_union_right)
  have counts := SixBlocks86.residual_counts G ht order mass cap six bad a b da db close
  have lo : 5≤(N i∩W).card := counts.2.2.2.2 i hi
  have seven : (N i∩W).card≠7 := by
    rcases choice with h|h <;> rw [h]
    · exact not_seven G ht order mass cap six bad a i da (deg i hi)
    · exact not_seven G ht order mass cap six bad b i db (deg i hi)
  have matchRoot (j) (d : G.degree j=9) (e : N i∩W=N i∩N j) (z : r=0) : N i=N j := by
    have full : (N i∩N j).card=9 := by rw [←e]; omega
    have li := eq_of_subset_of_card_le (show N i∩N j⊆N i from inter_subset_left) (by rw [full,sz i (deg i hi)])
    have ri := eq_of_subset_of_card_le (show N i∩N j⊆N j from inter_subset_right) (by rw [full,sz j d])
    exact li.symm.trans ri
  refine ⟨sum,choice,⟨fun z => choice.imp (fun h => matchRoot a da h z) (fun h => matchRoot b db h z),?_⟩,by omega,?_⟩
  · intro c
    have incl : N i⊆W := c.elim (fun h => h ▸ subset_union_left) (fun h => h ▸ subset_union_right)
    have h := inter_eq_left.mpr incl; rw [h,sz i (deg i hi)] at sum; omega
  · intro eight
    by_cases z : r=0
    · exact Or.inl z
    obtain ⟨k,hk⟩ := card_pos.mp (show 0<(N i∩K).card by change 0<r; omega)
    have small := rows_disjoint G ht W ((G.mem_neighborFinset i k).mp (mem_inter.mp hk).1)
    have dk : 4≤(N k∩W).card := (counts.2.2.2.1 k (mem_inter.mp hk).2).2
    have cardW := card_union_add_card_inter (N a) (N b)
    rw [sz a da,sz b db,eight] at cardW
    change W.card+8=9+9 at cardW
    change (N i∩W).card+(N k∩W).card≤W.card at small
    omega


set_option maxHeartbeats 1000000 in
private theorem one_other (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b c : V) (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8)
    (ac : G.neighborFinset c≠G.neighborFinset a) (bc : G.neighborFinset c≠G.neighborFinset b)
    (cover : ∀ i,G.degree i=9 → G.neighborFinset i=G.neighborFinset a ∨ G.neighborFinset i=G.neighborFinset b ∨ G.neighborFinset i=G.neighborFinset c) :
    let A := univ.filter fun i => G.degree i=9
    let N (i : V) := G.neighborFinset i
    let W := N a∪N b
    let K := Aᶜ\W
    let U := N c∩K
    let C := A.filter fun i => N i=N c
    let g := (G.induce (K : Set V)).edgeFinset.card
    let m := (N a∩N b).card
    ((m=6 ∧ U.card=3 ∧ ((C.card=2 ∧ g=3) ∨ (C.card=3 ∧ g=0))) ∨
      (m=8 ∧ U.card=4 ∧ C.card=3 ∧ g=5)) ∧
    (∀ k∈K,(N k∩A).card=if k∈U then C.card else 0) ∧
    (∀ k∈K,(N k∩W).card+(N k∩A).card+(N k∩K).card=8) := by
  classical
  intro A N W K U C g m
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have hc : c∈A := mem_filter.mpr ⟨mem_univ _,dc⟩
  have bounds := SixBlocks86.residual_counts G ht order mass cap six bad a b da db close
  obtain ⟨ks,count,attach,lo,_⟩ := bounds
  change K.card+2=m at ks
  have r := residual_high_rows G ht order mass cap six bad a b da db close c hc
  change _+U.card=9 ∧ _ ∧ (U.card=0 ↔ N c=N a ∨ N c=N b) ∧ _ at r
  have nz : U.card≠0 := fun z => (r.2.2.1.mp z).elim ac bc
  have cc : C.card≤3 := by
    by_contra! large
    have sub : C⊆univ.filter (fun j => N j=N c) := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact bad (four_common_nines_cut G ht order (by omega) c dc (large.trans_le (card_le_card sub)))
  have cw : 0<C.card := card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,rfl⟩⟩
  have off (i) (hi : i∈A) (ne : N i≠N c) : N i⊆W := by
    have opts : N i=N a ∨ N i=N b ∨ N i=N c := cover i (deg i hi)
    rcases opts with h|h|h
    · rw [h]; exact subset_union_left
    · rw [h]; exact subset_union_right
    · contradiction
  have val (i) (hi : i∈A) : (N i∩K).card=if i∈C then U.card else 0 := by
    by_cases h : i∈C
    · rw [if_pos h,(mem_filter.mp h).2]
    · rw [if_neg h]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro x hx; exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (off i hi (fun e => h (mem_filter.mpr ⟨hi,e⟩)) (mem_inter.mp hx).1)
  have sum := sum_congr (s₁:=A) rfl val
  have filter : A.filter (fun i => i∈C)=C := by
    ext i; simp only [mem_filter]; constructor
    · exact And.right
    · intro h; exact ⟨(mem_filter.mp h).1,h⟩
  rw [sum_ite,sum_const,sum_const_zero,add_zero,Nat.nsmul_eq_mul,filter] at sum
  change (∑ i∈A,(N i∩K).card)+g+7=4*K.card at count
  change 4*K.card≤14+(∑ i∈A,(N i∩K).card) at attach
  rw [sum] at count attach
  have per (k) (hk : k∈K) : (N k∩A).card=if k∈U then C.card else 0 := by
    have flip (i) : i∈N k ↔ k∈N i := by simp [N,G.adj_comm k i]
    by_cases ku : k∈U
    · rw [if_pos ku]; apply congrArg card; ext i
      constructor
      · intro hi
        obtain ⟨ki,ai⟩ := mem_inter.mp hi
        apply mem_filter.mpr; refine ⟨ai,?_⟩; by_contra ne
        exact (mem_sdiff.mp hk).2 (off i ai ne ((flip i).mp ki))
      · intro hi; obtain ⟨ai,e⟩ := mem_filter.mp hi
        exact mem_inter.mpr ⟨(flip i).mpr (e ▸ (mem_inter.mp ku).1),ai⟩
    · rw [if_neg ku]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro i hi; obtain ⟨ki,ai⟩ := mem_inter.mp hi
      by_cases e : N i=N c
      · exact ku (mem_inter.mpr ⟨e ▸ (flip i).mp ki,hk⟩)
      · exact (mem_sdiff.mp hk).2 (off i ai e ((flip i).mp ki))
  have ia := (obstruction_profile G ht order cap bad).1
  have lows (i) (d : G.degree i=9) : N i⊆Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia i (mem_filter.mpr ⟨mem_univ _,d⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (lows a da) (lows b db)
  have wac : Wᶜ=A∪K := by
    ext x; have t (ax : x∈A) : x∉W := fun w => mem_compl.mp (wl w) ax
    by_cases ax : x∈A
    · simp [K,ax,t ax]
    · simp [K,ax]
  have dis : Disjoint A K := disjoint_left.mpr fun _ ax hk => mem_compl.mp (mem_sdiff.mp hk).1 ax
  have split (k) (hk : k∈K) : (N k∩W).card+(N k∩A).card+(N k∩K).card=8 := by
    have t := mask_add G k W Wᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ k).card=G.degree k by simp [mask],wac,mask_add G k A K dis,(lo k hk).1] at t
    change 8=(N k∩W).card+((N k∩A).card+(N k∩K).card) at t; omega
  refine ⟨?_,per,split⟩
  have fourK (four : m=6) : K.card=4 := by omega
  have noFour (four : m=6) (u : U.card=4) : False := by
    have eq : U=K := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ind : Independent G K := fun x hx y hy => neighbor_independent G ht c x y
      (mem_inter.mp (eq.ge hx)).1 (mem_inter.mp (eq.ge hy)).1
    have zero := independent_zero G K ind
    change (∑ x∈K,(mask G K x).card)=0 at zero
    have vol : (∑ x∈K,(mask G K x).card)=2*g := FiveHighParts.induced_volume G K
    rw [vol] at zero
    change 2*g=0 at zero; rw [u] at count; omega
  rcases close with m6|m8
  · left; change m=6 at m6
    have k4 := fourK m6
    have tr : (G.induce (K : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn
    have limit := tr.card_edgeFinset_le
    rw [show Fintype.card (K : Set V)=4 from (Fintype.card_coe K).trans k4] at limit
    change g≤4 at limit
    rcases r.2.2.2.1 with z|one|three|four
    · contradiction
    · change U.card=1 at one; rw [one] at count; omega
    · change U.card=3 at three; rw [three] at count; exact ⟨m6,three,by omega⟩
    · exact (noFour m6 four).elim
  · right
    have cases := r.2.2.2.2 m8
    change m=8 at m8
    rcases cases with z|three|four
    · contradiction
    · change U.card=3 at three; rw [three] at attach; omega
    · change U.card=4 at four; rw [four] at attach count
      exact ⟨m8,four,by omega,by omega⟩

private theorem third_type (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8)
    (few : ((univ.filter fun x => G.degree x=9).image (fun i => G.neighborFinset i)).card≤3) :
    let N (i : V) := G.neighborFinset i
    ∃ c, G.degree c=9 ∧ N c≠N a ∧ N c≠N b ∧ ∀ i,G.degree i=9 → N i=N a ∨ N i=N b ∨ N i=N c := by
  classical
  intro N
  let A := univ.filter fun i => G.degree i=9
  let T := A.image N
  let K := Aᶜ\(N a∪N b)
  let g := (G.induce (K : Set V)).edgeFinset.card
  let h := ∑ x∈A,(N x∩K).card
  have eqs := SixBlocks86.residual_counts G ht order mass cap six bad a b da db close
  have sz := eqs.1; change K.card+2=(N a∩N b).card at sz
  have cnt : h+g+7=4*K.card := eqs.2.1
  have low : 4*K.card≤14+h := eqs.2.2.1
  have pos : 0<h := by
    rcases close with m|m
    · change (N a∩N b).card=6 at m
      have tr : (G.induce (K : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn
      have bound := tr.card_edgeFinset_le
      rw [show Fintype.card (K : Set V)=4 from (Fintype.card_coe K).trans (by omega)] at bound
      change g≤4 at bound; omega
    · change (N a∩N b).card=8 at m; omega
  obtain ⟨c,hc,hit⟩ : ∃ c∈A,0<(N c∩K).card := by
    by_contra! none
    have z := sum_eq_zero (s:=A) (fun i hi => show (N i∩K).card=0 by have := none i hi; omega)
    change h=0 at z; omega
  have root := (residual_high_rows G ht order mass cap six bad a b da db close c hc).2.2.1
  have different : ¬(N c=N a ∨ N c=N b) := fun yes => (Nat.ne_of_gt hit) (root.mpr yes)
  have ab : N a≠N b := by
    intro e; change (N a∩N b).card=6 ∨ (N a∩N b).card=8 at close
    rw [e,inter_self,show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db] at close; omega
  have inc (x) (d : G.degree x=9) : N x∈T := mem_image_of_mem N (mem_filter.mpr ⟨mem_univ _,d⟩ : x∈A)
  have dc := (mem_filter.mp hc).2
  have u : ({N a,N b,N c}:Finset (Finset V))⊆T := insert_subset (inc a da) (insert_subset (inc b db) (singleton_subset_iff.mpr (inc c dc)))
  have ca : N c≠N a := fun z => different (.inl z)
  have cb : N c≠N b := fun z => different (.inr z)
  have cardU : ({N a,N b,N c}:Finset (Finset V)).card=3 := by simp [ab,ca.symm,cb.symm]
  have eq := eq_of_subset_of_card_le u (cardU ▸ (show T.card≤3 from few))
  refine ⟨c,dc,ca,cb,?_⟩
  intro i di; simpa only [mem_insert,mem_singleton] using eq.ge (inc i di)

/-- At overlap eight, at most three distinct high neighbourhoods already
suffice for the seventeen-edge cut. -/
theorem eight_three_types_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (eight : (G.neighborFinset a∩G.neighborFinset b).card=8)
    (few : ((univ.filter fun x => G.degree x=9).image (fun i => G.neighborFinset i)).card≤3) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun i => G.degree i=9
  let N (i : V) := G.neighborFinset i
  let W := N a∪N b
  let K := Aᶜ\W
  obtain ⟨c,dc,ca,cb,cover⟩ := third_type G ht order mass cap six bad a b da db (.inr eight) few
  let U := N c∩K
  let J := K\U
  let g := (G.induce (K : Set V)).edgeFinset.card
  obtain ⟨cases,per,split⟩ := one_other G ht order mass cap six bad a b c da db dc (.inr eight) ca cb cover
  obtain ⟨_,u4,c3,g5⟩ := cases.resolve_left (fun h => by have n : (G.neighborFinset a∩G.neighborFinset b).card=6 := h.1; omega)
  change U.card=4 at u4
  have bounds := SixBlocks86.residual_counts G ht order mass cap six bad a b da db (.inr eight)
  have ks := bounds.1; rw [eight] at ks; change K.card+2=8 at ks
  have uk : U⊆K := inter_subset_right
  have jk : J⊆K := sdiff_subset
  have j2 : J.card=2 := by change (K\U).card=2; rw [card_sdiff_of_subset uk,u4]; omega
  obtain ⟨x,y,xy,jset⟩ := card_eq_two.mp j2
  have jx : x∈J := jset ▸ by simp
  have jy : y∈J := jset ▸ by simp
  have jsum (f : V → ℕ) : (∑ i∈J,f i)=f x+f y := by rw [jset]; simp [xy]
  have low (k) (hk : k∈K) : 4≤(mask G W k).card := (bounds.2.2.2.1 k hk).2
  have inside (k) (hk : k∈U) : (N k∩K).card≤1 := by
    have s := split k (uk hk); have p := per k (uk hk)
    change (N k∩A).card=if k∈U then _ else 0 at p
    rw [if_pos hk,c3] at p
    change (N k∩W).card+(N k∩A).card+(N k∩K).card=8 at s
    have z : 4≤(N k∩W).card := low k (uk hk); omega
  have small := sum_le_sum (s:=U) inside
  rw [sum_const,u4,Nat.nsmul_eq_mul] at small
  have du : Disjoint J U := sdiff_disjoint
  have all := sdiff_union_of_subset uk
  change J∪U=K at all
  have adjSum : (∑ z∈J,(mask G J z).card)=if G.Adj x y then 2 else 0 := by
    rw [jsum,jset]
    by_cases e : G.Adj x y <;> simp [mask,inter_comm _ ({x,y}:Finset V),Finset.inter_eq_left.mpr,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,e,G.adj_comm y x]
  have ind : Independent G U := fun x hx y hy => neighbor_independent G ht c x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have vol := volume_peel G J U du
  have vK : (∑ k∈K,(mask G K k).card)=2*g := FiveHighParts.induced_volume G K
  change g=5 at g5
  rw [all,independent_zero G U ind,adjSum,vK,g5] at vol
  change 2*5+0=(if G.Adj x y then 2 else 0)+2*(∑ z∈U,(N z∩K).card) at vol
  have edge : G.Adj x y := by by_contra n; rw [if_neg n] at vol; omega
  rw [if_pos edge] at vol
  have total := vK
  rw [g5] at total
  change (∑ z∈K,(mask G K z).card)=2*5 at total
  rw [←all,sum_union du,jsum,all] at total
  change (N x∩K).card+(N y∩K).card+(∑ z∈U,(N z∩K).card)=2*5 at total
  have remaining (v) (hv : v∈J) : (N v∩K).card+(N v∩W).card=8 ∧ (N v∩K).card≤4 := by
    have s := split v (jk hv); have p := per v (jk hv)
    change (N v∩A).card=if v∈U then _ else 0 at p
    rw [if_neg (mem_sdiff.mp hv).2] at p
    change (N v∩W).card+(N v∩A).card+(N v∩K).card=8 at s
    have h : 4≤(N v∩W).card := low v (jk hv); omega
  have rx := remaining x jx; have ry := remaining y jy
  have wsize := card_union_add_card_inter (N a) (N b)
  rw [show (N a).card=9 from (G.card_neighborFinset_eq_degree _).trans da,
      show (N b).card=9 from (G.card_neighborFinset_eq_degree _).trans db,eight] at wsize
  change W.card+8=9+9 at wsize
  have coverW : (N x∩W)∪(N y∩W)=W := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    have d : Disjoint (N x∩W) (N y∩W) := mask_disjoint G ht W edge
    rw [card_union_of_disjoint d]; omega
  let Z := W\N c
  have z5 : Z.card=5 := by
    have chk := (residual_high_rows G ht order mass cap six bad a b da db (.inr eight) c (mem_filter.mpr ⟨mem_univ _,dc⟩)).1
    change (N c∩W).card+U.card=9 at chk
    have z := card_sdiff_add_card_inter W (N c)
    rw [inter_comm W (N c)] at z; change Z.card+_=W.card at z; omega
  have sparse (v) (hv : v∈J) (d : 2≤(N v∩K).card) : (N v∩Z).card≤1 := by
    have notFull : ¬N v∩K⊆J := by
      intro sub
      have eq := eq_of_subset_of_card_le sub (by omega)
      have loop := (mem_inter.mp (eq.ge hv)).1
      exact G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp loop)
    obtain ⟨u,hit,out⟩ := not_subset.mp notFull
    have hu : u∈U := by by_contra no; exact out (mem_sdiff.mpr ⟨(mem_inter.mp hit).2,no⟩)
    have nu := (mem_inter.mp hu).1
    have adj := (G.mem_neighborFinset v u).mp (mem_inter.mp hit).1
    have inc : N u∩W⊆Z := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h =>
      neighbor_independent G ht c u z nu h ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)⟩
    have disj := (mask_disjoint G ht Z adj).mono_right (show N u∩W⊆mask G Z u from fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,inc hz⟩)
    have cnt := card_le_card (union_subset (show N v∩Z⊆Z from inter_subset_right) inc)
    change Disjoint (N v∩Z) (N u∩W) at disj
    rw [card_union_of_disjoint disj,z5] at cnt
    have lo : 4≤(N u∩W).card := low u (uk hu); omega
  have a1 := sparse x jx (by omega); have a2 := sparse y jy (by omega)
  have inc : Z⊆(N x∩Z)∪(N y∩Z) := by
    intro z hz
    rcases mem_union.mp (coverW.ge (mem_sdiff.mp hz).1) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp h).1,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp h).1,hz⟩)
  have cnt := (card_le_card inc).trans (card_union_le _ _); omega

private theorem end_twins (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (b c : V) (db : G.degree b=9) (_dc : G.degree c=9) (bc : (G.neighborFinset c∩G.neighborFinset b).card=3) :
    ((univ.filter fun i => G.degree i=9).filter fun i => G.neighborFinset i=G.neighborFinset c).card≤2 := by
  classical
  let A := univ.filter fun i => G.degree i=9
  let C := A.filter fun i => G.neighborFinset i=G.neighborFinset c
  let n (i : V) := (G.neighborFinset i∩G.neighborFinset b).card
  let T := A.filter fun i => n i≤4
  have budget := SevenPairs86.high_overlap_budget_86 G ht order mass cap bad b db
  change _+(∑ i∈T,(9-2*n i))≤A.card at budget
  have row (i) (hi : i∈C) : n i=3 := by dsimp [n]; rw [(mem_filter.mp hi).2,bc]
  have sub : C⊆T := fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(row i hi).le.trans (by decide)⟩
  have small := sum_le_sum_of_subset (f:=fun i => 9-2*n i) sub
  rw [sum_congr (s₁:=C) rfl (fun i hi => show 9-2*n i=3 by rw [row i hi]),sum_const,Nat.nsmul_eq_mul] at small
  change A.card=6 at six; change C.card≤2; omega

private theorem star_center (K U : Finset V) (z : V) (dis : z∉U) (parts : K=insert z U) (u3 : U.card=3)
    (ind : Independent G U) (edges : (G.induce (K : Set V)).edgeFinset.card=3) : ∀ x∈U,G.Adj z x := by
  classical
  have dj : Disjoint U {z} := disjoint_singleton_right.mpr dis
  have cover : U∪{z}=K := by rw [parts,union_comm,singleton_union]
  have vol := volume_peel G U {z} dj
  have off := independent_zero G {z} (fun x hx y hy => by rw [mem_singleton.mp hx,mem_singleton.mp hy]; exact G.loopless.irrefl _)
  have total : (∑ k∈K,(mask G K k).card)=2*3 := (FiveHighParts.induced_volume G K).trans (congrArg (2*·) edges)
  rw [cover,off,total,independent_zero G U ind,sum_singleton] at vol
  have eq : mask G K z=mask G U z := by
    ext x
    simp only [mask,mem_inter,parts,mem_insert]
    constructor
    · rintro ⟨h,hs⟩
      rcases hs with hz|hu
      · subst x
        exact (G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h)).elim
      · exact ⟨h,hu⟩
    · rintro ⟨h,hu⟩
      exact ⟨h,Or.inr hu⟩
  rw [eq] at vol
  have same := eq_of_subset_of_card_le (show mask G U z⊆U from inter_subset_right) (by omega)
  intro x hx; exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (same.ge hx)).1

set_option maxHeartbeats 1000000 in
private theorem two_six_pairs (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b c : V) (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9)
    (ab : (G.neighborFinset a∩G.neighborFinset b).card=6) (ac : (G.neighborFinset a∩G.neighborFinset c).card=6)
    (bc : G.neighborFinset b≠G.neighborFinset c)
    (cover : ∀ i,G.degree i=9 → G.neighborFinset i=G.neighborFinset a ∨ G.neighborFinset i=G.neighborFinset b ∨ G.neighborFinset i=G.neighborFinset c) : False := by
  classical
  let A := univ.filter fun i => G.degree i=9
  let L := Aᶜ
  let N (i : V) := G.neighborFinset i
  let S := N a
  let X := N b\S
  let Y := N c\S
  let I := X∪Y
  let D := S∪I
  let Kb := L\(S∪N b)
  let Kc := L\(S∪N c)
  have sz (i) (d : G.degree i=9) : (N i).card=9 := (G.card_neighborFinset_eq_degree _).trans d
  have droot (i) (_di : G.degree i=9) (meet : (S∩N i).card=6) : N i≠S := by
    intro e; rw [e,inter_self,sz a da] at meet; omega
  have swap (i) (di : G.degree i=9) : N i=N a ∨ N i=N c ∨ N i=N b := by
    have opts := cover i di; exact opts.imp_right Or.symm
  have l := (one_other G ht order mass cap six bad a b c da db dc (.inl ab) (droot c dc ac) bc.symm cover).1
  have r := (one_other G ht order mass cap six bad a c b da dc db (.inl ac) (droot b db ab) bc swap).1
  obtain ⟨_,u3,endsC⟩ := l.resolve_right (fun q => by have t : (G.neighborFinset a∩G.neighborFinset b).card=8 := q.1; omega)
  obtain ⟨_,v3,endsB⟩ := r.resolve_right (fun q => by have t : (G.neighborFinset a∩G.neighborFinset c).card=8 := q.1; omega)
  change (N c∩Kb).card=3 at u3
  change (N b∩Kc).card=3 at v3
  have cardDiff (i) (di : G.degree i=9) (m : (S∩N i).card=6) : (N i\S).card=3 := by
    have h := card_sdiff_add_card_inter (N i) S
    rw [inter_comm (N i) S,m,sz i di] at h; omega
  have x3 : X.card=3 := cardDiff b db ab
  have y3 : Y.card=3 := cardDiff c dc ac
  have eqY : N c∩Kb=Y := eq_of_subset_of_card_le (fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,
    fun hs => (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_union_left _ hs)⟩) (by omega)
  have eqX : N b∩Kc=X := eq_of_subset_of_card_le (fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,
    fun hs => (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_union_left _ hs)⟩) (by omega)
  have yk : Y⊆Kb := eqY ▸ inter_subset_right
  have xk : X⊆Kc := eqX ▸ inter_subset_right
  have sep : Disjoint X Y := disjoint_left.mpr fun i xi yi =>
    (mem_sdiff.mp (yk yi)).2 (mem_union_right _ (mem_sdiff.mp xi).1)
  have sepS : Disjoint S I := disjoint_left.mpr fun _ hs h => (mem_union.mp h).elim (fun x => (mem_sdiff.mp x).2 hs) (fun y => (mem_sdiff.mp y).2 hs)
  have ic : I.card=6 := by change (X∪Y).card=6; rw [card_union_of_disjoint sep,x3,y3]
  have ds : D.card=15 := by change (S∪I).card=15; rw [card_union_of_disjoint sepS,sz a da,ic]
  have ia := (obstruction_profile G ht order cap bad).1
  have low (i) (d : G.degree i=9) : N i⊆L := fun x hx => mem_compl.mpr fun ax =>
    ia i (mem_filter.mpr ⟨mem_univ _,d⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have dl : D⊆L := union_subset (low a da) (union_subset (fun _ h => low b db (mem_sdiff.mp h).1) (fun _ h => low c dc (mem_sdiff.mp h).1))
  have l16 : L.card=16 := by rw [show L=Aᶜ from rfl,card_compl,order,show A.card=6 from six]
  have one : (L\D).card=1 := by rw [card_sdiff_of_subset dl,l16,ds]
  obtain ⟨z,only⟩ := card_eq_one.mp one
  have hz : z∈L\D := only ▸ mem_singleton_self _
  have zout := (mem_sdiff.mp hz).2
  have zd : Disjoint D {z} := disjoint_singleton_right.mpr zout
  have all : D∪{z}=L := by rw [←only,union_sdiff_of_subset dl]
  have iz (i) (hi : i∈L) (out : i∉D) : i=z := mem_singleton.mp (only ▸ mem_sdiff.mpr ⟨hi,out⟩)
  have kb : Kb=insert z Y := by
    ext i; constructor
    · intro hi; by_cases h : i∈D
      · have off := (mem_sdiff.mp hi).2
        rcases mem_union.mp h with s|ii
        · exact (off (mem_union_left _ s)).elim
        · rcases mem_union.mp ii with x|y
          · exact (off (mem_union_right _ (mem_sdiff.mp x).1)).elim
          · exact mem_insert_of_mem y
      · exact mem_insert.mpr (Or.inl (iz i (mem_sdiff.mp hi).1 h))
    · intro hi; rcases mem_insert.mp hi with rfl|y
      · refine mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,?_⟩
        intro q; apply zout; rcases mem_union.mp q with s|b'
        · exact mem_union_left _ s
        · by_cases s : i∈S
          · exact mem_union_left _ s
          · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨b',s⟩))
      · exact yk y
  have kc : Kc=insert z X := by
    ext i; constructor
    · intro hi; by_cases h : i∈D
      · have off := (mem_sdiff.mp hi).2
        rcases mem_union.mp h with s|ii
        · exact (off (mem_union_left _ s)).elim
        · rcases mem_union.mp ii with x|y
          · exact mem_insert_of_mem x
          · exact (off (mem_union_right _ (mem_sdiff.mp y).1)).elim
      · exact mem_insert.mpr (Or.inl (iz i (mem_sdiff.mp hi).1 h))
    · intro hi; rcases mem_insert.mp hi with rfl|x
      · refine mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,?_⟩
        intro q; apply zout; rcases mem_union.mp q with s|c'
        · exact mem_union_left _ s
        · by_cases s : i∈S
          · exact mem_union_left _ s
          · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨c',s⟩))
      · exact xk x
  have indep (i : V) : Independent G (N i) := fun x hx y hy => neighbor_independent G ht i x y hx hy
  have ix : Independent G X := fun x hx y hy => indep b x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have iy : Independent G Y := fun x hx y hy => indep c x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  obtain ⟨x,hx,y,hy,edge⟩ : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! no
    have ind : Independent G I := by
      intro x hx y hy
      rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
      · exact ix x h y k
      · exact no x h y k
      · exact fun adj => no y k x h adj.symm
      · exact iy x h y k
    have sizeA : A.card=6 := six
    have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
    have vol := volume_peel G Aᶜ A disjoint_compl_left
    rw [show Aᶜ∪A=univ by rw [union_comm,union_compl],independent_zero G A ia] at vol
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol
    rw [sum_congr rfl deg,sum_const,sizeA,Nat.nsmul_eq_mul] at vol
    change 2*86+0=(∑ i∈L,(mask G L i).card)+2*(6*9) at vol
    have rem := volume_peel G D {z} zd
    rw [all] at rem
    simp only [sum_singleton] at rem
    have zvol : (mask G L z).card≤8 := by
      have ne : G.degree z≠9 := fun h => mem_compl.mp (mem_sdiff.mp hz).1 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have sub := card_le_card (show mask G L z⊆N z from inter_subset_left)
      have nine := cap z
      change (mask G L z).card≤(G.neighborFinset z).card at sub
      rw [G.card_neighborFinset_eq_degree] at sub; omega
    have core := volume_union G S I sepS
    rw [independent_zero G S (indep a),independent_zero G I ind] at core
    change (∑ i∈D,(mask G D i).card)=0+0+2*(∑ i∈I,(mask G S i).card) at core
    have bound (j) (_dj : G.degree j=9) (m : (S∩N j).card=6) (i) (hi : i∈N j) : (mask G S i).card≤3 := by
      have incl : mask G S i⊆S\N j := fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
        fun vj => indep j i hi v vj ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)⟩
      have n := card_sdiff_add_card_inter S (N j); rw [m,sz a da] at n
      have lim := card_le_card incl; omega
    have rows := sum_le_sum (s:=I) (fun i hi => show (mask G S i).card≤3 from (mem_union.mp hi).elim
      (fun h => bound b db ab i (mem_sdiff.mp h).1) (fun h => bound c dc ac i (mem_sdiff.mp h).1))
    rw [sum_const,ic,Nat.nsmul_eq_mul] at rows; omega
  have compB := (SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a b da db (.inl ab)).1
  have compC := (SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a c da dc (.inl ac)).1
  have coverS : (S∩N b)∪(S∩N c)=S := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro v vs; by_contra no
    have vb : v∉N b := fun h => no (mem_union_left _ (mem_inter.mpr ⟨vs,h⟩))
    have vc : v∉N c := fun h => no (mem_union_right _ (mem_inter.mpr ⟨vs,h⟩))
    have vx := compB v (mem_sdiff.mpr ⟨vs,vb⟩) x hx
    have vy := compC v (mem_sdiff.mpr ⟨vs,vc⟩) y hy
    exact neighbor_independent G ht v x y ((G.mem_neighborFinset _ _).mpr vx) ((G.mem_neighborFinset _ _).mpr vy) edge
  have overlapEnd : (N b∩N c).card=3 := by
    have eq : (S∩N b)∩(S∩N c)=N b∩N c := by
      ext v; constructor
      · intro h; exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp (mem_inter.mp h).2).2⟩
      · intro h
        have vs : v∈S := by by_contra no; exact disjoint_left.mp sep (mem_sdiff.mpr ⟨(mem_inter.mp h).1,no⟩) (mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩)
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨vs,(mem_inter.mp h).1⟩,mem_inter.mpr ⟨vs,(mem_inter.mp h).2⟩⟩
    have count := card_union_add_card_inter (S∩N b) (S∩N c)
    change (S∩N b).card=6 at ab; change (S∩N c).card=6 at ac
    rw [coverS,eq,ab,ac,sz a da] at count; omega
  have smallB := end_twins G ht order mass cap six bad c b dc db overlapEnd
  have smallC := end_twins G ht order mass cap six bad b c db dc (by simpa only [inter_comm] using overlapEnd)
  have eB : (G.induce (Kb : Set V)).edgeFinset.card=3 := (endsC.resolve_right (fun q => by
    have h : ((univ.filter fun i => G.degree i=9).filter fun i => G.neighborFinset i=G.neighborFinset c).card=3 := q.1
    omega)).2
  have eC : (G.induce (Kc : Set V)).edgeFinset.card=3 := (endsB.resolve_right (fun q => by
    have h : ((univ.filter fun i => G.degree i=9).filter fun i => G.neighborFinset i=G.neighborFinset b).card=3 := q.1
    omega)).2
  have zx := star_center G Kc X z (fun h => zout (mem_union_right _ (mem_union_left _ h))) kc x3 ix eC x hx
  have zy := star_center G Kb Y z (fun h => zout (mem_union_right _ (mem_union_right _ h))) kb y3 iy eB y hy
  exact neighbor_independent G ht z x y ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy) edge

/-- Six degree-nine vertices with at most three neighbourhoods have a cut
with at most seventeen monochromatic edges. -/
theorem six_three_types_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (few : ((univ.filter fun x => G.degree x=9).image (fun i => G.neighborFinset i)).card≤3) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  obtain ⟨a,b,da,db,close⟩ := SixBlocks86.close_pair G ht order mass cap six bad
  rcases close with ab|eight
  · obtain ⟨c,dc,ca,cb,cover⟩ := third_type G ht order mass cap six bad a b da db (.inl ab) few
    have opts := (one_other G ht order mass cap six bad a b c da db dc (.inl ab) ca cb cover).1
    have u3 := (opts.resolve_right (fun q => by
      have h : (G.neighborFinset a∩G.neighborFinset b).card=8 := q.1
      omega)).2.1
    have rows := residual_high_rows G ht order mass cap six bad a b da db (.inl ab) c (mem_filter.mpr ⟨mem_univ _,dc⟩)
    let N (v : V) := G.neighborFinset v
    let W := N a∪N b
    let K := (univ.filter fun i => G.degree i=9)ᶜ\W
    change (N c∩K).card=3 at u3
    have sum : (N c∩W).card+(N c∩K).card=9 := rows.1
    have w6 : (N c∩W).card=6 := by omega
    rcases rows.2.1 with ha|hb
    · have ac : (N a∩N c).card=6 := by rw [inter_comm]; exact (congrArg card ha).symm.trans w6
      exact two_six_pairs G ht order mass cap six bad a b c da db dc ab ac cb.symm cover
    · have bc : (N b∩N c).card=6 := by rw [inter_comm]; exact (congrArg card hb).symm.trans w6
      apply two_six_pairs G ht order mass cap six bad b a c db da dc (by simpa only [inter_comm] using ab) bc ca.symm
      intro i hi
      rcases cover i hi with t|t|t
      · exact .inr (.inl t)
      · exact .inl t
      · exact .inr (.inr t)
  · exact bad (eight_three_types_cut G ht order mass cap six a b da db eight few)

/-- At least four distinct degree-nine neighbourhoods survive in any maximal
obstruction of the specified order, size and degree cap. -/
theorem four_types_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    A.card=6 ∧ (∀ a∈A,∀ b∈A,¬G.Adj a b) ∧ 4≤(A.image (fun i => G.neighborFinset i)).card := by
  classical
  obtain ⟨six,ind⟩ := SevenPairs86.exactly_six G sat order mass cap bad
  refine ⟨six,ind,?_⟩
  by_contra! few
  exact bad (six_three_types_cut G sat.prop order mass cap six (by omega))

#print axioms residual_high_rows
#print axioms eight_three_types_cut
#print axioms six_three_types_cut
#print axioms four_types_necessary
end Erdos23AdjacentNine.CloseRows86
