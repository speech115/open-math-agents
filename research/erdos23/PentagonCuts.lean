import DominatingPentagon

/-! Three cut certificates for dominated pentagons at density 86. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PentagonCuts
open PentagonClasses
open private neighbor_independent mono from AdjacentNine
open private PentagonClasses.rep PentagonClasses.shape from PentagonClasses
open private DominatingPentagon.in_residual DominatingPentagon.opposite from DominatingPentagon
open private PathExchange.six_of_full PathExchange.exhaust from PathExchange

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two single attachments at i exhaust the edge budget opposite i.
Every residual edge then meets the representative at i. -/
theorem double_star (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    (i : Fin 5) (two : 2≤(singleClass G f i).card) {x y : V} (xy : G.Adj x y)
    (hx : i+2∉trace G f x ∧ i+3∉trace G f x) (hy : i+2∉trace G f y ∧ i+3∉trace G f y) :
    x=f i ∨ y=f i := by
  classical
  obtain ⟨a,am,b,bm,ab⟩ := one_lt_card.mp two
  obtain ⟨l,r,li,ri,edge⟩ := DominatingPentagon.opposite i
  have root := edges (i+2)
  rw [edge] at root
  let R := (G.neighborFinset (f (i+2))∪G.neighborFinset (f (i+3)))ᶜ
  have small := ClawCut.at_most_two_residual_edges G sat order mass cap root
    (PathExchange.six_of_full G sat.prop order root (full _) (full _)) bad
  have tf := PentagonClasses.rep G sat.prop edges i
  have fr : f i∈R := DominatingPentagon.in_residual G (tf ▸ l) (tf ▸ r)
  have mem (t : V) (tm : t∈singleClass G f i) : t∈R ∧ G.Adj (f i) t := by
    have tt : trace G f t={i} := (mem_filter.mp tm).2
    exact ⟨DominatingPentagon.in_residual G (by simpa only [tt,mem_singleton] using li)
      (by simpa only [tt,mem_singleton] using ri),(mem_filter.mp (tt ▸ mem_singleton_self i : i∈trace G f t)).2⟩
  have ex := PathExchange.exhaust G R small fr (mem a am).1 (mem b bm).1 ab (mem a am).2 (mem b bm).2
    x (DominatingPentagon.in_residual G hx.1 hx.2) y (DominatingPentagon.in_residual G hy.1 hy.2) xy
  tauto

private abbrev Tag := Fin 5 × Fin 3
-- Kinds are cycle representatives, other double attachments, and single attachments.
private def pattern (a : Tag) := if a.2=2 then {a.1} else tips a.1
private def outside (k : Fin 5) (a : Tag) : Bool :=
  decide (k+2∉pattern a ∧ k+3∉pattern a)
private def allowed (s : Fin 5 → ℕ) (a b : Tag) : Bool :=
  decide (Disjoint (pattern a) (pattern b) ∧
    (a.2=0 → a.1∈pattern b) ∧ (b.2=0 → b.1∈pattern a) ∧
    ∀ k : Fin 5, 2≤s k → outside k a=true → outside k b=true → a=(k,0) ∨ b=(k,0))
private noncomputable def block (f : Fin 5 → V) (a : Tag) : Finset V := by
  classical
  exact if a.2=0 then {f a.1} else if a.2=1 then (pairClass G f a.1).erase (f a.1) else singleClass G f a.1

private theorem describe {f : Fin 5 → V} (ht : G.CliqueFree 3) (edges : ∀ k,G.Adj (f k) (f (k+1)))
    (a : Tag) (x : V) (xm : x∈block G f a) : trace G f x=pattern a ∧ (a.2=0 ↔ x=f a.1) := by
  rcases a with ⟨i,t⟩
  fin_cases t
  · simp [block] at xm
    subst x
    simp [pattern,PentagonClasses.rep G ht edges]
  · have h : x∈(pairClass G f i).erase (f i) := by simpa [block] using xm
    simpa [pattern] using And.intro (mem_filter.mp (mem_erase.mp h).2).2 (mem_erase.mp h).1
  · have h : x∈singleClass G f i := by simpa [block] using xm
    have tx : trace G f x={i} := (mem_filter.mp h).2
    have ne : x≠f i := by
      rintro rfl
      have impossible : ∀ j : Fin 5,tips j≠{j} := by decide
      exact impossible i ((PentagonClasses.rep G ht edges i).symm.trans tx)
    simpa [pattern] using And.intro tx ne

private theorem index_unique : ∀ a b : Tag,pattern a=pattern b →
    (a.1=b.1 ∧ ((a.2=0 ↔ b.2=0) → a=b)) := by decide

private theorem edge_allowed (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    {a b : Tag} {x y : V} (xm : x∈block G f a) (ym : y∈block G f b) (xy : G.Adj x y) :
    allowed (fun i => (singleClass G f i).card) a b=true := by
  classical
  obtain ⟨tx,ax⟩ := describe G sat.prop edges a x xm
  obtain ⟨ty,ay⟩ := describe G sat.prop edges b y ym
  have rt {t : Tag} {v : V} (tv : trace G f v=pattern t) (atZero : t.2=0 ↔ v=f t.1)
      {k : Fin 5} (eq : v=f k) : t=(k,0) := by
    have tags : pattern t=pattern (k,0) := by rw [←tv,eq,PentagonClasses.rep G sat.prop edges]; rfl
    have ⟨idx,unique⟩ := index_unique _ _ tags
    exact unique (by simp [atZero,idx,eq])
  apply decide_eq_true
  refine ⟨disjoint_left.mpr ?_,?_,?_,?_⟩
  · intro k kx ky
    have kxt : k∈trace G f x := tx ▸ kx
    have kyt : k∈trace G f y := ty ▸ ky
    have adjx : G.Adj (f k) x := (mem_filter.mp kxt).2
    have adjy : G.Adj (f k) y := (mem_filter.mp kyt).2
    exact neighbor_independent G sat.prop (f k) x y ((G.mem_neighborFinset _ _).mpr adjx)
      ((G.mem_neighborFinset _ _).mpr adjy) xy
  · intro h
    rw [←ty]
    exact mem_filter.mpr ⟨mem_univ _,ax.mp h ▸ xy⟩
  · intro h
    rw [←tx]
    exact mem_filter.mpr ⟨mem_univ _,ay.mp h ▸ xy.symm⟩
  · intro k two ka kb
    have oa : k+2∉trace G f x ∧ k+3∉trace G f x := by simpa [outside,tx] using ka
    have ob : k+2∉trace G f y ∧ k+3∉trace G f y := by simpa [outside,ty] using kb
    exact (double_star G sat order mass cap bad f edges full k two xy oa ob).imp (rt tx ax) (rt ty ay)

private theorem partition {f : Fin 5 → V} (ht : G.CliqueFree 3)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (dom : ∀ x,∃ i,G.Adj (f i) x) :
    ∃ label : V → Tag,∀ a,univ.filter (fun x => label x=a)=block G f a := by
  classical
  have ex (x : V) : ∃ a : Tag,x∈block G f a := by
    have sh := PentagonClasses.shape G ht edges x
    obtain ⟨j,jx⟩ := dom x
    have jm : j∈trace G f x := mem_filter.mpr ⟨mem_univ _,jx⟩
    by_cases two : (trace G f x).card=2
    · obtain ⟨i,ti⟩ := sh.2.1 two
      by_cases isRep : x=f i
      · exact ⟨(i,0),by simpa [block] using isRep⟩
      · have xm : x∈pairClass G f i := mem_filter.mpr ⟨mem_univ _,ti⟩
        exact ⟨(i,1),by simpa [block] using And.intro isRep xm⟩
    · have one := card_pos.mpr ⟨j,jm⟩
      obtain ⟨i,si⟩ := card_eq_one.mp (show (trace G f x).card=1 by omega)
      have xm : x∈singleClass G f i := mem_filter.mpr ⟨mem_univ _,si⟩
      exact ⟨(i,2),by simpa [block] using xm⟩
  let label (x : V) := Classical.choose (ex x)
  have own (x : V) : x∈block G f (label x) := Classical.choose_spec (ex x)
  refine ⟨label,fun a => ?_⟩
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro eq
    exact eq ▸ own x
  · intro xm
    obtain ⟨tx,repX⟩ := describe G ht edges (label x) x (own x)
    obtain ⟨ta,repA⟩ := describe G ht edges a x xm
    obtain ⟨idx,unique⟩ := index_unique _ _ (tx.symm.trans ta)
    apply unique
    simp only [repX,repA,idx]

private def singles (b : Fin 3) : Fin 5 → ℕ :=
  ![![0,0,0,2,2],![0,0,1,1,2],![0,0,1,2,1]] b
private def widths (b : Fin 3) : Fin 5 → ℕ :=
  ![![4,6,4,2,2],![4,5,4,2,3],![5,5,3,2,3]] b
private def pivot (b : Fin 3) : Fin 5 := if b=2 then 3 else 4
private def weight (b : Fin 3) (a : Tag) : ℕ :=
  if a.2=0 then 1 else if a.2=1 then widths b a.1-1 else singles b a.1
private def remaining (b : Fin 3) (a : Tag) : ℕ :=
  if a=(pivot b,2) then weight b a-1 else weight b a
private def shade (b : Fin 3) (a : Tag) : Bool :=
  if a.2=2 then decide ((b=1 ∧ a.1=2) ∨ (b=2 ∧ (a.1=2 ∨ a.1=3)))
  else decide (a.1=1 ∨ (b≠2 ∧ a.1=3) ∨ a.1=4)
private def fee (b : Fin 3) (a d : Tag) : ℕ :=
  if allowed (singles b) a d && decide (shade b a=shade b d) then 1 else 0

private theorem numerical : ∀ b : Fin 3,(∑ a : Tag,remaining b a * ∑ d : Tag,remaining b d * fee b a d)≤28 := by
  decide

omit [Fintype V] in
private theorem grouped {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset V) (label : V → ι) (w : ι → ℕ)
    (sizes : ∀ i,(T.filter fun x => label x=i).card=w i) (v : ι → ℕ) :
    (∑ x∈T,v (label x))=∑ i,w i*v i := by
  classical
  rw [←sum_fiberwise T label (fun x => v (label x))]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ _x∈T.filter (fun x => label x=i),v i := sum_congr rfl fun x xm => congrArg v (mem_filter.mp xm).2
    _ = w i*v i := by rw [sum_const,sizes,Nat.nsmul_eq_mul]

/-- With the cycle labelled cyclically, the profiles (0,0,0,2,2), (0,0,1,1,2) and (0,0,1,2,1)
each have a cut losing at most seventeen edges. -/
theorem consecutive_singletons_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (f : Fin 5 → V) (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    (dom : ∀ x,∃ i,G.Adj (f i) x)
    (prof : (fun i => (singleClass G f i).card)=![0,0,0,2,2] ∨
            (fun i => (singleClass G f i).card)=![0,0,1,1,2] ∨
            (fun i => (singleClass G f i).card)=![0,0,1,2,1]) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨b,s⟩ : ∃ b : Fin 3,(fun i => (singleClass G f i).card)=singles b := by
    rcases prof with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have n (i : Fin 5) : (pairClass G f i).card=widths b i := by
    have eq := (class_widths G sat.prop f edges full i).2
    change 2*(pairClass G f i).card + _ + _ + _ = _ at eq
    have h (k : Fin 5) : (singleClass G f k).card=singles b k := congrFun s k
    simp only [h] at eq
    have calcEq : ∀ (p : Fin 3) (k : Fin 5),
        2*widths p k + singles p k + singles p (k-1) + singles p (k+1) =
        8+singles p (k-2)+singles p (k+2) := by decide
    have := calcEq b i
    omega
  obtain ⟨label,fib⟩ := partition G sat.prop edges dom
  have sizes (a : Tag) : (univ.filter fun x => label x=a).card=weight b a := by
    rw [fib]
    rcases a with ⟨i,t⟩
    have repM : f i∈pairClass G f i := mem_filter.mpr ⟨mem_univ _,PentagonClasses.rep G sat.prop edges i⟩
    fin_cases t
    · simp [block,weight]
    · simp [block,weight,card_erase_of_mem repM,n]
    · simpa [block,weight] using congrFun s i
  have own (x : V) : x∈block G f (label x) := (fib _ ▸ (mem_filter.mpr ⟨mem_univ _,rfl⟩ : x∈univ.filter fun y => label y=label x))
  have dp : (singleClass G f (pivot b)).card=2 :=
    (congrFun s (pivot b)).trans ((by decide : ∀ m : Fin 3,singles m (pivot m)=2) b)
  obtain ⟨p,pm,r,rm,pr⟩ := one_lt_card.mp (show 1<(singleClass G f (pivot b)).card by omega)
  obtain ⟨z,zm,dz⟩ : ∃ z∈singleClass G f (pivot b),G.degree z<8 := by
    rcases (DominatingPentagon.single_attachment_bounds G sat order mass cap bad f edges full (pivot b)).2 p pm r rm pr with h|h
    · exact ⟨p,pm,h⟩
    · exact ⟨r,rm,h⟩
  have zblock : z∈block G f (pivot b,2) := by simpa [block] using zm
  rw [←fib] at zblock
  have lz : label z=(pivot b,2) := (mem_filter.mp zblock).2
  let T := (univ : Finset V).erase z
  have amounts (a : Tag) : (T.filter fun x => label x=a).card=remaining b a := by
    have erase : T.filter (fun x => label x=a)=(univ.filter fun x => label x=a).erase z := by ext x; simp [T,and_comm]
    rw [erase]
    by_cases h : a=(pivot b,2)
    · have mem : z∈univ.filter (fun x => label x=a) := mem_filter.mpr ⟨mem_univ _,lz.trans h.symm⟩
      simp only [card_erase_of_mem mem,sizes,remaining,if_pos h]
    · have nm : z∉univ.filter (fun x => label x=a) := fun m => h ((mem_filter.mp m).2.symm.trans lz)
      simp only [erase_eq_of_notMem nm,sizes,remaining,if_neg h]
  let c (x : V) := shade b (label x)
  have each (x y : V) : mono G c x y ≤ fee b (label x) (label y) := by
    by_cases yes : G.Adj x y ∧ c x=c y
    · have allow := edge_allowed G sat order mass cap bad f edges full (own x) (own y) yes.1
      rw [s] at allow
      have colour : shade b (label x)=shade b (label y) := yes.2
      simp [mono,yes,fee,allow,colour]
    · simp [mono,yes]
  have cost : lossOn G T c≤28 := calc
    lossOn G T c ≤ ∑ x∈T,∑ y∈T,fee b (label x) (label y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => each x y
    _ = ∑ a,remaining b a * ∑ d,remaining b d * fee b a d := by
      simp_rw [grouped T label (remaining b) amounts (fee b _)]
      exact grouped T label (remaining b) amounts (fun a => ∑ d,remaining b d * fee b a d)
    _ ≤ 28 := numerical b
  obtain ⟨d,hd⟩ := extend_cut G T {z} c (by simp [T])
  have allV : T∪{z}=univ := by ext x; by_cases h : x=z <;> simp [T,h]
  rw [allV,sum_singleton] at hd
  exact bad ⟨d,by omega⟩

private def turn (r k : Fin 5) (rev : Bool) := if rev then r-k else r+k
private theorem turns : ∀ (r : Fin 5) (rev : Bool),
    Function.Bijective (fun k => turn r k rev) ∧
    ∀ k,turn r (k+1) rev=turn r k rev+1 ∨ turn r k rev=turn r (k+1) rev+1 := by decide

/-- Normalized profiles left after the three cut certificates. The entries
are multiplicities of the single attachments in cyclic order. -/
def remainingProfile (t : Fin 4) : Fin 5 → ℕ :=
  ![![0,0,2,0,2],![0,1,0,1,2],![0,1,1,0,2],![0,1,1,1,1]] t

private def seven (a : Fin 5 → Fin 3) : Prop :=
    ∃ (r : Fin 5) (rev : Bool),
      (∃ b : Fin 3,∀ k,(a (turn r k rev) : ℕ)=singles b k) ∨
      (∃ t : Fin 4,∀ k,(a (turn r k rev) : ℕ)=remainingProfile t k)

-- Reducing the sum test first discards most of the 3^5 possible vectors.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem seven_profiles : ∀ (a b c d e : Fin 3),
    a.val+b.val+c.val+d.val+e.val=4 → seven ![a,b,c,d,e] := by
  unfold seven
  decide

omit [Fintype V] in
private theorem single_iff {f : Fin 5 → V} {x : V} {i : Fin 5} :
    trace G f x={i} ↔ ∀ k,G.Adj (f k) x ↔ k=i := by
  constructor
  · intro h k
    have eq := Finset.ext_iff.mp h k
    simpa only [trace,mem_filter,mem_univ,true_and,mem_singleton] using eq
  · intro h
    ext k
    simpa only [trace,mem_filter,mem_univ,true_and,mem_singleton] using h k

/-- Every dominating full-degree pentagon in a counterexample has one
of the four remaining profiles up to rotation and reversal. -/
theorem four_remaining_profiles (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) (dom : ∀ x,∃ i,G.Adj (f i) x) :
    ∃ (r : Fin 5) (rev : Bool) (t : Fin 4),∀ k,
      (singleClass G f (if rev then r-k else r+k)).card=remainingProfile t k := by
  classical
  let s (i : Fin 5) := (singleClass G f i).card
  have empty : (univ.filter fun x => (trace G f x).card=0)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨i,ix⟩ := dom x
    have xm : i∈trace G f x := mem_filter.mpr ⟨mem_univ _,ix⟩
    exact notMem_empty i (card_eq_zero.mp (mem_filter.mp h).2 ▸ xm)
  have four := (four_missing_incidences G sat.prop order f edges full).1
  simp only [empty,card_empty,mul_zero,zero_add] at four
  have count (x : V) : (∑ i : Fin 5,if trace G f x={i} then 1 else 0 : ℕ)=
      if (trace G f x).card=1 then 1 else 0 := by
    by_cases h : (trace G f x).card=1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      simp [hi]
    · have ne (i : Fin 5) : trace G f x≠{i} := fun eq => h (by simp [eq])
      simp [h,ne]
  have sum : ∑ i,s i=4 := calc
    _ = ∑ i : Fin 5,∑ x : V,if trace G f x={i} then 1 else 0 := by simp [s,singleClass]
    _ = ∑ x : V,if (trace G f x).card=1 then 1 else 0 := by rw [sum_comm]; simp_rw [count]
    _ = 4 := by simpa only [sum_boole,Nat.cast_id] using four
  let a (i : Fin 5) : Fin 3 := ⟨s i,Nat.lt_succ_of_le (DominatingPentagon.single_attachment_bounds G sat order mass cap bad f edges full i).1⟩
  have listing : ![a 0,a 1,a 2,a 3,a 4]=a := by funext i; fin_cases i <;> rfl
  have tot : (a 0).val+(a 1).val+(a 2).val+(a 3).val+(a 4).val=4 := by
    simpa [a,Fin.sum_univ_succ,Nat.add_assoc] using sum
  have cert := seven_profiles _ _ _ _ _ tot
  rw [listing] at cert
  obtain ⟨r,rev,h⟩ := cert
  rcases h with ⟨b,hb⟩|⟨t,ht⟩
  · let perm (k) := turn r k rev
    let g (k) := f (perm k)
    obtain ⟨bij,next⟩ := turns r rev
    have ge (k) : G.Adj (g k) (g (k+1)) := by
      change G.Adj (f (turn r k rev)) (f (turn r (k+1) rev))
      rcases next k with eq|eq
      · rw [eq]; exact edges _
      · rw [eq]; exact (edges _).symm
    have gd (x : V) : ∃ i,G.Adj (g i) x := by
      obtain ⟨j,jx⟩ := dom x
      obtain ⟨k,eq⟩ := bij.2 j
      exact ⟨k,by simpa [g,perm,eq] using jx⟩
    have eqs (i) : singleClass G g i=singleClass G f (perm i) := by
      ext x
      simp only [singleClass,mem_filter,mem_univ,true_and,single_iff]
      constructor
      · intro h j
        obtain ⟨k,rfl⟩ := bij.2 j
        exact (h k).trans bij.1.eq_iff.symm
      · intro h k
        exact (h (perm k)).trans bij.1.eq_iff
    have eqp : (fun i => (singleClass G g i).card)=singles b := by
      funext i
      rw [eqs]
      exact hb i
    apply False.elim (bad (consecutive_singletons_cut G sat order mass cap g ge (fun k => full _) gd ?_))
    fin_cases b <;> first | exact Or.inl eqp | exact Or.inr (Or.inl eqp) | exact Or.inr (Or.inr eqp)
  · exact ⟨r,rev,t,ht⟩

#print axioms four_remaining_profiles
#print axioms double_star
#print axioms consecutive_singletons_cut
end Erdos23AdjacentNine.PentagonCuts
