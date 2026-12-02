import PentagonCuts

/-! Degree deficits rule out two further pentagon attachment profiles. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PentagonDeficit
open PentagonClasses
open private PentagonCuts.Tag PentagonCuts.block PentagonCuts.partition PentagonCuts.describe
  PentagonCuts.allowed PentagonCuts.edge_allowed from PentagonCuts
open private PentagonClasses.rep from PentagonClasses
open private DominatingPentagon.in_residual DominatingPentagon.opposite from DominatingPentagon
open private PathExchange.six_of_full PathExchange.exhaust from PathExchange

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def low (X : Finset V) := X.filter fun w => G.degree w<8
private noncomputable def row (z : V) (X : Finset V) := X.filter (G.Adj z)
private noncomputable def high (z : V) (X : Finset V) := X.filter fun w => G.degree w=8 ∧ G.Adj z w

private theorem split_row (cap : ∀ w,G.degree w≤8) (z : V) (X : Finset V) :
    (row G z X).card≤(high G z X).card+(low G X).card := by
  classical
  apply (card_le_card ?_).trans (card_union_le (high G z X) (low G X))
  intro w wm
  obtain ⟨wx,zw⟩ := mem_filter.mp wm
  by_cases dw : G.degree w=8
  · exact mem_union_left _ (mem_filter.mpr ⟨wx,dw,zw⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨wx,lt_of_le_of_ne (cap w) dw⟩)

/-- On two consecutive double-attachment classes, a vertex can meet many
degree-eight neighbours on at most one side, even after both representatives
are omitted. Low-degree vertices on the opposite side are charged separately. -/
theorem flank_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) (z : V)
    (i j : Fin 5) (step : FullCycle.step i j=true) :
    let X := (pairClass G f i).erase (f i)
    let Y := (pairClass G f j).erase (f j)
    (X.filter (G.Adj z)).card+(Y.filter (G.Adj z)).card ≤
      max (X.card+(Y.filter fun w => G.degree w<8).card)
        (max (Y.card+(X.filter fun w => G.degree w<8).card)
          (2+(X.filter fun w => G.degree w<8).card+(Y.filter fun w => G.degree w<8).card)) := by
  classical
  intro X Y
  change (row G z X).card+(row G z Y).card≤max (X.card+(low G Y).card)
    (max (Y.card+(low G X).card) (2+(low G X).card+(low G Y).card))
  have sx := split_row G cap z X
  have sy := split_row G cap z Y
  have bx : (row G z X).card≤X.card := card_le_card (filter_subset ..)
  have by' : (row G z Y).card≤Y.card := card_le_card (filter_subset ..)
  have sub (k : Fin 5) : high G z ((pairClass G f k).erase (f k))⊆high G z (pairClass G f k) :=
    fun _ m => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩
  by_cases hx : (high G z X).Nonempty
  · by_cases hy : (high G z Y).Nonempty
    · have rev : FullCycle.step j i=true := by simpa [FullCycle.step,or_comm] using step
      have a := (card_le_card (sub j)).trans (witness_rectangle G sat order mass cap bad f edges full i j step z (hx.mono (sub i)))
      have b := (card_le_card (sub i)).trans (witness_rectangle G sat order mass cap bad f edges full j i rev z (hy.mono (sub j)))
      change (high G z Y).card≤1 at a
      change (high G z X).card≤1 at b
      omega
    · have h := not_nonempty_iff_eq_empty.mp hy
      rw [h,card_empty] at sy
      omega
  · have h := not_nonempty_iff_eq_empty.mp hx
    rw [h,card_empty] at sx
    omega

private theorem own_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) (i : Fin 5)
    (z : V) (zm : z∈singleClass G f i) :
    (row G z ((pairClass G f i).erase (f i))).card≤1 := by
  classical
  obtain ⟨l,r,li,ri,eq⟩ := DominatingPentagon.opposite i
  have root := edges (i+2)
  rw [eq] at root
  let R := (G.neighborFinset (f (i+2))∪G.neighborFinset (f (i+3)))ᶜ
  have small := ClawCut.at_most_two_residual_edges G sat order mass cap root
    (PathExchange.six_of_full G sat.prop order root (full _) (full _)) bad
  have tr : trace G f z={i} := (mem_filter.mp zm).2
  have zr : z∈R := DominatingPentagon.in_residual G (by simpa only [tr,mem_singleton] using li)
    (by simpa only [tr,mem_singleton] using ri)
  have fz : G.Adj (f i) z := (mem_filter.mp (tr ▸ mem_singleton_self i : i∈trace G f z)).2
  have inside {x : V} (tx : trace G f x=tips i) : x∈R := DominatingPentagon.in_residual G (tx ▸ l) (tx ▸ r)
  apply card_le_one.mpr
  intro x xm y ym
  obtain ⟨xc,zx⟩ := mem_filter.mp xm
  obtain ⟨yc,zy⟩ := mem_filter.mp ym
  obtain ⟨xf,xp⟩ := mem_erase.mp xc
  obtain ⟨yf,yp⟩ := mem_erase.mp yc
  have ex := PathExchange.exhaust G R small zr (inside (PentagonClasses.rep G sat.prop edges i))
    (inside (mem_filter.mp xp).2) xf.symm fz.symm zx z zr y (inside (mem_filter.mp yp).2) zy
  have yz := zy.ne
  grind

private def profile (b : Bool) : Fin 5 → ℕ := if b then ![0,1,0,1,2] else ![0,0,2,0,2]
private def widths (b : Bool) : Fin 5 → ℕ := if b then ![3,5,4,3,3] else ![4,4,4,2,4]
private def size (b : Bool) (a : PentagonCuts.Tag) : ℕ :=
  if a.2=0 then 1 else if a.2=1 then widths b a.1 - 1 else profile b a.1
-- The two nonrepresentative flank blocks are counted together below.
private def extra (b : Bool) (i : Fin 5) (a : PentagonCuts.Tag) : ℕ :=
  if a=(i+2,1) ∨ a=(i-2,1) then 0
  else if PentagonCuts.allowed (profile b) (i,2) a then
    if a=(i,1) then min 1 (size b a) else size b a
  else 0
private def limit (b : Bool) (i : Fin 5) (l : Fin 5 → ℕ) : ℕ :=
  let j := i+2
  let k := i-2
  (∑ a,extra b i a) + max (size b (j,1)+l k) (max (size b (k,1)+l j) (2+l j+l k))
private def needed (b : Bool) (i : Fin 5) (l : Fin 5 → ℕ) : ℕ :=
  max (if profile b i=2 then 1 else 0) (profile b i * (8-limit b i l))

-- The five low-vertex counts have sum at most four. Cache the fixed block
-- capacities so reduction only has to evaluate the five variable counts.
private def other (b : Bool) : Fin 5 → ℕ :=
  if b then ![0,5,0,3,2] else ![0,0,3,0,3]
private theorem other_ok : ∀ b i,0<profile b i → (∑ a,extra b i a)=other b i := by decide
private def numericalNeed (b : Bool) (i : Fin 5) (l : Fin 5 → ℕ) : ℕ :=
  let j := i+2
  let k := i-2
  let cap := other b i + max (size b (j,1)+l k) (max (size b (k,1)+l j) (2+l j+l k))
  max (if profile b i=2 then 1 else 0) (profile b i*(8-cap))
private theorem quick (b : Bool) (i : Fin 5) (l : Fin 5 → ℕ) :
    needed b i l=numericalNeed b i l := by
  by_cases h : 0<profile b i
  · simp only [needed,numericalNeed,limit,other_ok b i h]
  · have hz : profile b i=0 := by omega
    simp [needed,numericalNeed,hz]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem impossible : ∀ (a b c d e : Fin 5),a.val+b.val+c.val+d.val+e.val≤4 →
    ∀ p : Bool,let l := ![a.val,b.val,c.val,d.val,e.val]
    4 < ∑ i,(l i+numericalNeed p i l) := by decide

private theorem low_charge (X : Finset V) :
    (low G X).card≤∑ x∈X,(8-G.degree x) := by
  classical
  have each (x : V) (m : x∈low G X) : 1≤8-G.degree x := by
    have h : G.degree x<8 := (mem_filter.mp m).2
    omega
  have count := sum_le_sum each
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at count
  exact count.trans (sum_le_sum_of_subset (filter_subset ..))

/-- A counterexample cannot have separated double attachments (0,0,2,0,2)
or the mixed profile (0,1,0,1,2). -/
theorem deficit_profiles_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (f : Fin 5 → V) (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    (dom : ∀ x,∃ i,G.Adj (f i) x)
    (prof : (fun i => (singleClass G f i).card)=![0,0,2,0,2] ∨
            (fun i => (singleClass G f i).card)=![0,1,0,1,2]) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨b,s⟩ : ∃ b : Bool,(fun i => (singleClass G f i).card)=profile b := by
    rcases prof with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have n (i : Fin 5) : (pairClass G f i).card=widths b i := by
    have eq := (class_widths G sat.prop f edges full i).2
    change 2*(pairClass G f i).card + _ + _ + _ = _ at eq
    have h (k : Fin 5) : (singleClass G f k).card=profile b k := congrFun s k
    simp only [h] at eq
    have calcEq : ∀ (p : Bool) (k : Fin 5),
        2*widths p k + profile p k + profile p (k-1) + profile p (k+1) =
        8+profile p (k-2)+profile p (k+2) := by decide
    have := calcEq b i
    omega
  let B := PentagonCuts.block G f
  obtain ⟨label,fib⟩ := PentagonCuts.partition G sat.prop edges dom
  have sz (a : PentagonCuts.Tag) : (B a).card=size b a := by
    rcases a with ⟨i,t⟩
    have repM : f i∈pairClass G f i := mem_filter.mpr ⟨mem_univ _,PentagonClasses.rep G sat.prop edges i⟩
    fin_cases t
    · simp [B,PentagonCuts.block,size]
    · simp [B,PentagonCuts.block,size,card_erase_of_mem repM,n]
    · simpa [B,PentagonCuts.block,size] using congrFun s i
  have groupSum (cost : V → ℕ) : (∑ a,∑ x∈B a,cost x)=∑ x,cost x := by
    change (∑ a,∑ x∈PentagonCuts.block G f a,cost x)=_
    simp_rw [←fib]
    exact sum_fiberwise univ label cost
  let l (i : Fin 5) := (low G (B (i,1))).card
  let D (i : Fin 5) := ∑ x∈singleClass G f i,(8-G.degree x)
  have budget : (∑ i,(l i+D i))≤4 := by
    have eq := groupSum (fun x => 8-G.degree x)
    rw [Fintype.sum_prod_type] at eq
    have leanTot := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at leanTot
    have tot : (∑ x,(8-G.degree x))=4 := by omega
    rw [tot] at eq
    rw [←eq]
    apply sum_le_sum
    intro i _
    have h := low_charge G (B (i,1))
    rw [Fin.sum_univ_three]
    have same : B (i,2)=singleClass G f i := by simp [B,PentagonCuts.block]
    rw [same]
    dsimp only [D,l]
    omega
  have degreeBound (i : Fin 5) (z : V) (zm : z∈singleClass G f i) : G.degree z≤limit b i l := by
    let R (a : PentagonCuts.Tag) := (row G z (B a)).card
    let j := i+2
    let k := i-2
    have total : (∑ a,R a)=G.degree z := by
      have g := groupSum (fun x => if G.Adj z x then 1 else 0)
      simpa [R,row,←G.card_neighborFinset_eq_degree,neighborFinset_eq_filter] using g
    have st : ∀ i : Fin 5,FullCycle.step (i+2) (i-2)=true := by decide
    have fl := flank_bound G sat order mass cap bad f edges full z j k (st i)
    have otherBlock (t : Fin 5) : B (t,1)=(pairClass G f t).erase (f t) := by simp [B,PentagonCuts.block]
    simp only [←otherBlock] at fl
    change R (j,1)+R (k,1)≤max ((B (j,1)).card+l k) (max ((B (k,1)).card+l j) (2+l j+l k)) at fl
    rw [sz,sz] at fl
    have zblock : z∈PentagonCuts.block G f (i,2) := by simpa [PentagonCuts.block] using zm
    have bounds (a : PentagonCuts.Tag) :
        R a≤(if a=(j,1) then R (j,1) else 0)+(if a=(k,1) then R (k,1) else 0)+extra b i a := by
      by_cases aj : a=(j,1)
      · subst a; simp; omega
      by_cases ak : a=(k,1)
      · subst a; simp; omega
      simp only [if_neg aj,if_neg ak,zero_add]
      have no : ¬(a=(i+2,1) ∨ a=(i-2,1)) := not_or.mpr ⟨aj,ak⟩
      simp only [extra,if_neg no]
      have cardBound : R a≤size b a := (card_le_card (filter_subset ..)).trans_eq (sz a)
      by_cases allow : PentagonCuts.allowed (profile b) (i,2) a=true
      · rw [if_pos allow]
        split
        · rename_i own
          subst a
          exact le_min (by simpa only [R,otherBlock] using own_bound G sat order mass cap bad f edges full i z zm) cardBound
        · exact cardBound
      · rw [if_neg allow]
        apply Nat.le_zero.mpr
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro w wm
        obtain ⟨wc,zw⟩ := mem_filter.mp wm
        have yes := PentagonCuts.edge_allowed G sat order mass cap bad f edges full zblock wc zw
        exact allow (s ▸ yes)
    have bound := sum_le_sum (s:=univ) fun a _ => bounds a
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,total] at bound
    change G.degree z ≤ (∑ a,extra b i a)+max (size b (j,1)+l k) (max (size b (k,1)+l j) (2+l j+l k))
    omega
  have per (i : Fin 5) : needed b i l≤D i := by
    have sizes := congrFun s i
    apply max_le
    · split
      · rename_i two
        obtain ⟨x,xm,y,ym,xy⟩ := one_lt_card.mp (show 1<(singleClass G f i).card by simpa only [sizes,two] using (by decide : 1<2))
        have small (z : V) (zm : z∈singleClass G f i) (lo : G.degree z<8) : 1≤D i := by
          have h := single_le_sum (f:=fun w => 8-G.degree w) (fun w _ => Nat.zero_le _) zm
          change 8-G.degree z≤D i at h
          omega
        exact ((DominatingPentagon.single_attachment_bounds G sat order mass cap bad f edges full i).2 x xm y ym xy).elim (small x xm) (small y ym)
      · exact Nat.zero_le _
    · have count := sum_le_sum (s:=singleClass G f i) fun z zm => Nat.sub_le_sub_left (degreeBound i z zm) 8
      simpa only [sum_const,Nat.nsmul_eq_mul,sizes] using count
  have lim (i : Fin 5) : l i≤4 := by
    have h := single_le_sum (s:=univ) (f:=fun j => l j+D j) (fun j _ => Nat.zero_le _) (mem_univ i)
    omega
  let a (i : Fin 5) : Fin 5 := ⟨l i,by have := lim i; omega⟩
  have tot : (a 0).val+(a 1).val+(a 2).val+(a 3).val+(a 4).val≤4 := by
    have le := sum_le_sum (s:=univ) fun (i : Fin 5) _ => Nat.le_add_right (l i) (D i)
    have small := le.trans budget
    simpa [a,Fin.sum_univ_succ,Nat.add_assoc] using small
  have listing : ![(a 0).val,(a 1).val,(a 2).val,(a 3).val,(a 4).val]=l := by funext i; fin_cases i <;> rfl
  have contradiction := impossible _ _ _ _ _ tot b
  change 4 < ∑ i,(![(a 0).val,(a 1).val,(a 2).val,(a 3).val,(a 4).val] i+
    numericalNeed b i ![(a 0).val,(a 1).val,(a 2).val,(a 3).val,(a 4).val]) at contradiction
  simp only [listing,←quick] at contradiction
  have combined := (sum_le_sum (s:=univ) fun (i : Fin 5) _ => Nat.add_le_add_left (per i) (l i)).trans budget
  exact (Nat.not_lt_of_ge combined) contradiction

open private PentagonCuts.turn PentagonCuts.turns PentagonCuts.single_iff from PentagonCuts

/-- Any specified vertex can be kept off a dominating full-degree cycle
whose single attachments have one of the two surviving cyclic profiles. -/
theorem two_profiles_avoiding_vertex (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : V) :
    ∃ f : Fin 5 → V,Function.Injective f ∧ (∀ k,f k≠q) ∧
      (∀ k,G.Adj (f k) (f (k+1))) ∧ (∀ k,G.degree (f k)=8) ∧
      (∀ x,∃ i,G.Adj (f i) x) ∧
      ((fun i => (singleClass G f i).card)=![0,1,1,0,2] ∨
       (fun i => (singleClass G f i).card)=![0,1,1,1,1]) := by
  classical
  obtain ⟨f,inj,away,edges,full,dom,_⟩ := DominatingPentagon.dominating_cycle_avoiding_vertex G sat order mass cap bad q
  obtain ⟨r,rev,t,ht⟩ := PentagonCuts.four_remaining_profiles G sat order mass cap bad f edges full dom
  let perm (k) := PentagonCuts.turn r k rev
  let g (k) := f (perm k)
  obtain ⟨bij,next⟩ := PentagonCuts.turns r rev
  have ge (k) : G.Adj (g k) (g (k+1)) := by
    change G.Adj (f (PentagonCuts.turn r k rev)) (f (PentagonCuts.turn r (k+1) rev))
    rcases next k with eq|eq
    · rw [eq]; exact edges _
    · rw [eq]; exact (edges _).symm
  have gd (x : V) : ∃ i,G.Adj (g i) x := by
    obtain ⟨j,jx⟩ := dom x
    obtain ⟨k,eq⟩ := bij.2 j
    exact ⟨k,by simpa [g,perm,eq] using jx⟩
  have eqs (i) : singleClass G g i=singleClass G f (perm i) := by
    ext x
    simp only [singleClass,mem_filter,mem_univ,true_and,PentagonCuts.single_iff]
    constructor
    · intro h j
      obtain ⟨k,rfl⟩ := bij.2 j
      exact (h k).trans bij.1.eq_iff.symm
    · intro h k
      exact (h (perm k)).trans bij.1.eq_iff
  have eqp : (fun i => (singleClass G g i).card)=PentagonCuts.remainingProfile t := by
    funext i; rw [eqs]; exact ht i
  have degrees (k) : G.degree (g k)=8 := full _
  refine ⟨g,inj.comp bij.1,fun k => away _,ge,degrees,gd,?_⟩
  have reject := fun h => bad (deficit_profiles_cut G sat order mass cap g ge degrees gd h)
  fin_cases t
  · exact (reject (.inl eqp)).elim
  · exact (reject (.inr eqp)).elim
  · exact .inl eqp
  · exact .inr eqp

#print axioms flank_bound
#print axioms deficit_profiles_cut
#print axioms two_profiles_avoiding_vertex
end Erdos23AdjacentNine.PentagonDeficit
