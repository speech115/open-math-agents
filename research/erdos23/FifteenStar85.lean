import ContactBudget85

/-! A cut obtained by moving vertices which see just one twin class
in an eight-vertex independent neighbourhood. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenStar85
open private N symN totalDeficit fiberSum from Deficit85
open private Independent mask transfer neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A triple of centres with the same eight neighbours yields the cut if
those neighbours have at most three different open neighbourhoods.
All statements about the classes concern the original graph. -/
theorem three_leaf_types_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun x => G.neighborFinset x)).card) (p : V) (dp : G.degree p=5)
    (c : V) (dc : G.degree c=8)
    (centres : 3≤(univ.filter fun x => G.neighborFinset x=G.neighborFinset c).card)
    (leaves : ((G.neighborFinset c).image fun x => G.neighborFinset x).card≤3) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  by_contra bad
  let W := N G c
  let R := Wᶜ
  let C := univ.filter fun x => N G x=W
  let J := W.image (N G)
  let F := fun j : Finset V => W.filter fun y => N G y=j
  have wc : W.card=8 := (G.card_neighborFinset_eq_degree c).trans dc
  have rc : R.card=14 := by change Wᶜ.card=14; rw [card_compl,order,wc]
  change J.card≤3 at leaves
  change 3≤C.card at centres
  have total : (∑ j∈J,(F j).card)=8 := (fiberSum G W).trans wc
  have upper (j) (jm : j∈J) : (F j).card≤3 := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp jm
    exact RowBound85.twin_cap_85 G sat.prop order mass cap bad v _ (fun x h => (mem_filter.mp h).2)
  have jc : J.card=3 := by
    have h := sum_le_sum upper
    rw [total,sum_const,Nat.nsmul_eq_mul] at h
    omega
  have lower (j) (jm : j∈J) : 2≤(F j).card := by
    have h := sum_le_sum (s:=J.erase j) (fun k km => upper k (mem_of_mem_erase km))
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem jm,jc] at h
    have e := add_sum_erase J (fun k => (F k).card) jm
    omega
  obtain ⟨small,sm,sc⟩ : ∃ j∈J,(F j).card≤2 := by
    by_contra! h
    have lim := sum_le_sum (s:=J) (fun j jm => show 3≤(F j).card from h j jm)
    rw [total,sum_const,Nat.nsmul_eq_mul,jc] at lim
    omega
  have lows := (ContactBudget85.low_contact_budget_85 G sat order mass cap types p dp bad).2.1
  have full (v) (vm : v∈W) : G.degree v=8 := by
    by_contra ne
    have d := cap v
    have unique := (mem_filter.mp (lows (mem_filter.mpr ⟨mem_univ v,by omega⟩))).2
    obtain ⟨u,um,uv⟩ := exists_mem_ne (s:=F (N G v)) (lower _ (mem_image_of_mem _ vm)) v
    exact uv (unique u (mem_filter.mp um).2)
  have wi : Independent G W := fun a ha b hb => neighbor_independent G sat.prop c a b ha hb
  have vol : (∑ x∈W,G.degree x)=64 := by
    rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,wc]
  have side (j) (jm : j∈J) : j⊆R := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp jm
    exact fun y hym => mem_compl.mpr fun yw => wi a ha y yw ((G.mem_neighborFinset _ _).mp hym)
  have colsize (j) (jm : j∈J) : j.card=8 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp jm
    exact (G.card_neighborFinset_eq_degree a).trans (full a ha)
  let tags := fun x : V => J.filter fun j => x∈j
  let T := fun j : Finset V => R.filter fun x => tags x={j}
  let δ := fun x => 8-G.degree x
  let w := fun j : Finset V => if j=small then 4 else 2
  have hit (x) (xr : x∈R) : (tags x).Nonempty := by
    by_contra nh
    have ind : Independent G (insert x W) := by
      have no (y) (yw : y∈W) : ¬G.Adj y x := fun e =>
        nh ⟨N G y,mem_filter.mpr ⟨mem_image_of_mem _ yw,(G.mem_neighborFinset _ _).mpr e⟩⟩
      intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|hw <;> rcases mem_insert.mp hb with rfl|hv
      · exact ab.ne rfl
      · exact no _ hv ab.symm
      · exact no _ hw ab
      · exact wi _ hw _ hv ab
    have bound := (show G.IsIndepSet (insert x W : Finset V) from fun _ ha _ hb _ => ind _ ha _ hb).card_le_indepNum
    rw [card_insert_of_notMem (mem_compl.mp xr),wc,Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad] at bound
    omega
  have single (x j) (eq : tags x={j}) : j∈J ∧ x∈j :=
    mem_filter.mp (eq.symm ▸ mem_singleton_self j : j∈tags x)
  have alltags (x) (hx : x∈C) : tags x=J := by
    apply filter_true_of_mem
    intro j jm
    obtain ⟨a,aw,rfl⟩ := mem_image.mp jm
    exact symN G ((mem_filter.mp hx).2.symm ▸ aw)
  have cr : C⊆R := by
    intro x hx
    exact mem_compl.mpr fun xw => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hx).2.symm ▸ xw : x∈N G x))
  have switch (j) (jm : j∈J) :
      (∑ _x∈T j,w j) ≤ 3+∑ x∈T j,δ x := by
    obtain ⟨a,aw,ea⟩ := mem_image.mp jm
    have tj (x) (xt : x∈T j) : x∈j := (single x j (mem_filter.mp xt).2).2
    have ind : Independent G (T j) := fun x hx y hy =>
      neighbor_independent G sat.prop a x y (ea.symm ▸ tj x hx : x∈N G a) (ea.symm ▸ tj y hy : y∈N G a)
    have dis : Disjoint W (T j) := disjoint_left.mpr fun _ h k => mem_compl.mp (mem_filter.mp k).1 h
    have sw := transfer G W (T j) dis wi ind
    have fail : 34<lossOn G univ (fun x => decide (x∈W∪T j)) := by
      by_contra! ok
      exact bad ⟨_,ok⟩
    rw [vol,mass] at sw
    have individual (x) (xt : x∈T j) : w j+2*(mask G W x).card≤G.degree x+δ x := by
      have sub : mask G W x⊆F j := by
        intro v vm
        obtain ⟨vx,vw⟩ := mem_inter.mp vm
        have t : N G v∈tags x := mem_filter.mpr ⟨mem_image_of_mem _ vw,symN G vx⟩
        exact mem_filter.mpr ⟨vw,mem_singleton.mp ((mem_filter.mp xt).2 ▸ t)⟩
      have m := card_le_card sub
      have d := cap x
      have u := upper j jm
      dsimp [δ,w]
      split_ifs with e
      · rw [e] at m; omega
      · omega
    have h := sum_le_sum individual
    simp only [sum_add_distrib,←mul_sum] at h
    omega
  have budget := sum_le_sum switch
  have oneDef (x) : (∑ j∈J,if tags x={j} then δ x else 0)≤δ x := by
    by_cases e : (tags x).card=1
    · obtain ⟨k,hk⟩ := card_eq_one.mp e
      simp [hk,(single x k hk).1]
    · have n (j : Finset V) : tags x≠{j} := fun eq => e (by rw [eq,card_singleton])
      simp [n]
  have debits : (∑ j∈J,∑ x∈T j,δ x)≤6 := by
    simp only [T,sum_filter]
    rw [sum_comm]
    exact (sum_le_sum fun x _ => oneDef x).trans ((sum_le_sum_of_subset (f:=δ) (subset_univ R)).trans_eq
      (totalDeficit G order mass cap))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,jc] at budget
  let score := fun x => ∑ j∈J,if tags x={j} then w j else 0
  have rewards : (∑ x∈R,score x)≤15 := by
    have e : (∑ j∈J,∑ _x∈T j,w j)=∑ x∈R,score x := by
      simp only [T,sum_filter,score]; rw [sum_comm]
    omega
  have hits : (∑ x∈R,(tags x).card)=24 := by
    have row (x) : (tags x).card=∑ j∈J,if x∈j then 1 else 0 := by simp [tags]
    simp_rw [row]
    rw [sum_comm]
    have each (j) (jm : j∈J) : (∑ x∈R,if x∈j then 1 else 0)=8 := by
      have h : (R.filter fun x => x∈j)=j := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun m => side j jm m)
      simpa only [sum_boole,Nat.cast_id,h] using colsize j jm
    rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul,jc]
  have misses : (∑ x∈R,if x∈small then 0 else 2)=12 := by
    have e (x : V) : (if x∈small then 0 else 2)=(if x∉small then 2 else 0) := by split_ifs <;> omega
    simp_rw [e,←sum_filter]
    rw [filter_notMem_eq_sdiff,sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (side small sm),rc,colsize small sm]
  have centresCount : 12≤∑ x∈R,if x∈C then 4 else 0 := by
    have e : (R.filter fun x => x∈C)=C := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun m => cr m)
    rw [←sum_filter,e,sum_const,Nat.nsmul_eq_mul]; omega
  have per (x) (xr : x∈R) : 8+(if x∈C then 4 else 0) ≤
      score x+4*(tags x).card+(if x∈small then 0 else 2) := by
    by_cases xc : x∈C
    · simp only [xc,if_true,alltags x xc,jc]; omega
    simp only [xc,if_false]
    have pos := card_pos.mpr (hit x xr)
    by_cases one : (tags x).card=1
    · obtain ⟨j,eq⟩ := card_eq_one.mp one
      obtain ⟨jm,xj⟩ := single x j eq
      have val : score x=w j := by simp [score,eq,jm]
      by_cases js : j=small
      · subst j; simp [val,w,one,xj]
      · have xm : x∉small := fun h => js (mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨sm,h⟩ : small∈tags x))).symm
        simp [val,w,one,js,xm]
    · omega
  have balance := sum_le_sum per
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,←mul_sum,hits,misses,rc] at balance
  omega

#print axioms three_leaf_types_cut_85
end Erdos23AdjacentNine.FifteenStar85
