import SingleIncidence

/-! Side degrees and the exceptional vertex in the one-deficit case. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private neighbor_independent residual_edge_frame from AdjacentNine
namespace FullCycle
open private nonroot_budget from FullCycle
open private sides distinct_sides from SingleIncidence
open SideCounts
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def counts (tag : V → Fin 5) (S : Finset V) (i : Fin 5) :=
  (S.filter (fun x => tag x=i)).card

omit [Fintype V] in
private theorem eligible (tag : V → Fin 5) (S : Finset V) (i : Fin 5) :
    (S.filter (fun y => step i (tag y)=true)).card=nextCount (counts tag S) i := by
  classical
  let B (t : Fin 5) := S.filter fun y => tag y=t
  have p : S.filter (fun y => step i (tag y)=true)=B (i-1)∪B (i+1) := by ext y; simp [B,sides,and_or_left]
  have dis : Disjoint (B (i-1)) (B (i+1)) := Finset.disjoint_left.mpr fun _ l r =>
    distinct_sides i ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
  rw [p,card_union_of_disjoint dis]; rfl

omit [Fintype V] in
private theorem sum_types (tag : V → Fin 5) (S : Finset V) (w : Fin 5 → ℕ) :
    (∑ i,counts tag S i*w i)=∑ x∈S,w (tag x) := by
  classical
  calc
    _ = ∑ i : Fin 5,∑ x∈S.filter (fun z => tag z=i), w (tag x) := by
      apply sum_congr rfl
      intro i _
      rw [show (∑ x∈S.filter (fun z => tag z=i),w (tag x))=∑ _x∈S.filter (fun z => tag z=i),w i from
        sum_congr rfl (fun x xm => congrArg w (mem_filter.mp xm).2)]
      simp [counts]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private noncomputable def regular (r s e : V) := ({r,s}:Finset V)ᶜ.erase e

private def relation (r s e : V) (tag : V → Fin 5) (Q : Finset V) : Prop :=
  ∀ x∈Q,∀ y∈Q,G.Adj x y ↔ step (tag x) (tag y)=true ∧
    ¬(G.Adj r x ∧ G.Adj r y) ∧ ¬(G.Adj s x ∧ G.Adj s y) ∧ ¬(G.Adj e x ∧ G.Adj e y)

private theorem root_row (ht : G.CliqueFree 3) {r s e : V} (rs : G.Adj r s)
    (er : e≠r) (es : e≠s) (tag : V → Fin 5) (Q : Finset V) (hq : Q=regular r s e)
    (rel : relation G r s e tag Q) (x : V) (xq : x∈Q) (rx : G.Adj r x) :
    let p := nextCount (counts tag Q) (tag x)
    let a := nextCount (counts tag (Q.filter (G.Adj r))) (tag x)
    let h := if G.Adj e x then 1 else 0
    G.degree x+a≤p+1+h ∧
    ((¬G.Adj e x ∨ ∀ y∈Q,step (tag x) (tag y)=true → ¬G.Adj e y) → G.degree x+a=p+1+h) := by
  classical
  intro p a h
  let A := Q.filter fun y => step (tag x) (tag y)=true
  let P := Q.filter (G.Adj r)
  have sx : ¬G.Adj s x := neighbor_independent G ht r s x
    ((G.mem_neighborFinset _ _).mpr rs) ((G.mem_neighborFinset _ _).mpr rx)
  have outside : G.neighborFinset x\Q=insert r (if G.Adj e x then {e} else ∅) := by
    ext y
    by_cases yr : y=r
    · subst y; simp [hq,regular,rx.symm]
    by_cases ys : y=s
    · subst y; by_cases ex : G.Adj e x <;> simp [rs.ne.symm,es.symm,ex,show ¬G.Adj x s from fun z => sx z.symm]
    by_cases ye : y=e
    · subst y; by_cases ex : G.Adj e x <;> simp [hq,regular,ex,er,G.adj_comm x e]
    · by_cases ex : G.Adj e x <;> simp [hq,regular,yr,ys,ye,ex]
  have extc : (G.neighborFinset x\Q).card=1+h := by
    rw [outside]; by_cases ex : G.Adj e x <;> simp [h,ex,er.symm]
  have outsideSum := card_sdiff_add_card_inter (G.neighborFinset x) Q
  rw [extc,G.card_neighborFinset_eq_degree] at outsideSum
  have part : A∩P=P.filter fun y => step (tag x) (tag y)=true := by ext y; simp [A,P]; tauto
  have potential := card_sdiff_add_card_inter A P
  rw [part,eligible,eligible] at potential
  change (A\P).card+a=p at potential
  have sub : G.neighborFinset x∩Q⊆A\P := by
    intro y m
    obtain ⟨xy,yq⟩ := mem_inter.mp m
    obtain ⟨ty,rr,_,_⟩ := (rel x xq y yq).mp ((G.mem_neighborFinset _ _).mp xy)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨yq,ty⟩,fun z => rr ⟨rx,(mem_filter.mp z).2⟩⟩
  refine ⟨by have := card_le_card sub; omega,?_⟩
  intro cond
  have eq : G.neighborFinset x∩Q=A\P := Subset.antisymm sub (by
    intro y m
    obtain ⟨ay,py⟩ := mem_sdiff.mp m
    obtain ⟨yq,ty⟩ := mem_filter.mp ay
    refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((rel x xq y yq).mpr ⟨ty,?_,?_,?_⟩),yq⟩
    · exact fun z => py (mem_filter.mpr ⟨yq,z.2⟩)
    · exact fun z => sx z.1
    · exact fun z => cond.elim (fun n => n z.1) (fun n => n y yq ty z.2))
  rw [eq] at outsideSum
  omega

private theorem rule_out (ht : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=86)
    (cap : ∀ x,G.degree x≤8) {r s e : V} (rs : G.Adj r s) (dr : G.degree r=7) (ds : G.degree s=7)
    (re : G.Adj r e) (es : e≠s) (Q F : Finset V) (hq : Q=regular r s e)
    (hf : F=(G.neighborFinset r∪G.neighborFinset s)ᶜ) (f : Fin 5 → V) (tag : V → Fin 5)
    (k : Fin 5) (index : k=1 ∨ k=2) (fk : G.degree (f k)=7)
    (fm : ∀ i,f i∈F ∧ tag (f i)=i)
    (nz : ∀ i,G.Adj (f i) e ↔ i=0)
    (rep : ∀ i,∀ x∈Q,G.Adj (f i) x ↔ step i (tag x)=true)
    (rel : relation G r s e tag Q)
    (complete : ∀ x∈F,∀ y∈F,G.Adj x y ↔ step (tag x) (tag y)=true)
    (width : counts tag Q=profile 0 k) (pat : Bool) (start : Fin 5) (rev : Bool)
    (ww : counts tag F=residual pat start rev) : False := by
  classical
  let P := Q.filter (G.Adj r)
  let D := Q.filter (G.Adj s)
  let a := counts tag P
  let b := counts tag D
  let n := counts tag Q
  let w := counts tag F
  have er := re.ne.symm
  have swap : Q=regular s r e := by rw [hq]; simp only [regular,pair_comm s r]
  have rel' : relation G s r e tag Q := by
    intro x xm y ym
    rw [rel x xm y ym]
    tauto
  have sep : Disjoint P D := Finset.disjoint_left.mpr fun x xp xd => neighbor_independent G ht x r s
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp xp).2.symm) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp xd).2.symm) rs
  have ef : e∉F := by simp [hf,re]
  have rnot : r∉F := by simp [hf,rs.symm]
  have snot : s∉F := by simp [hf,rs]
  have fq : F⊆Q := by intro x xm; simp [hq,regular]; exact ⟨fun h => ef (h ▸ xm),fun h => rnot (h ▸ xm),fun h => snot (h ▸ xm)⟩
  have parts : (P∪D)∪F=Q := by
    ext x
    by_cases h : x∈Q
    · simp only [P,D,mem_union,mem_filter,h,true_and,hf,mem_compl,G.mem_neighborFinset,iff_true]; tauto
    · simp [P,D,h,show x∉F from fun xf => h (fq xf)]
  have disF : Disjoint (P∪D) F := Finset.disjoint_left.mpr (by
    intro x xm xf
    have nots : ¬G.Adj r x ∧ ¬G.Adj s x := by simpa [hf] using xf
    exact (mem_union.mp xm).elim (fun p => nots.1 (mem_filter.mp p).2) (fun d => nots.2 (mem_filter.mp d).2))
  have inQ : P∪D⊆Q := fun _ z => (mem_union.mp z).elim (fun p => (mem_filter.mp p).1) (fun d => (mem_filter.mp d).1)
  have eno : e∉Q := by simp [hq,regular]
  have eroot : e∉({r,s}:Finset V) := by simp [er,es]
  have budgetSep : Disjoint ({r,s}:Finset V) (insert (f k) (insert e (P∪D))) := by
    refine Finset.disjoint_left.mpr fun x xr xm => ?_
    rcases mem_insert.mp xm with eq|other
    · subst x; exact (mem_compl.mp (mem_erase.mp (hq ▸ fq (fm k).1 : f k∈regular r s e)).2) xr
    rcases mem_insert.mp other with eq|pd
    · subst x; exact eroot xr
    · exact (mem_compl.mp (mem_erase.mp (hq ▸ inQ pd : x∈regular r s e)).2) xr
  have fnot : f k∉insert e (P∪D) := by
    intro h
    exact (mem_insert.mp h).elim (fun eq => ef (eq ▸ (fm k).1)) (fun z => Finset.disjoint_left.mp disF z (fm k).1)
  have budget := nonroot_budget G order mass cap rs dr ds _ budgetSep
  rw [sum_insert fnot,sum_insert (fun z => eno (inQ z)),sum_union sep,fk] at budget
  have smaller : (∑ x∈P,(8-G.degree x))+(∑ x∈D,(8-G.degree x))+(8-G.degree e)≤1 := by omega
  have split (i) : a i+w i+b i=n i := by
    have unionCount (X Y : Finset V) (dd : Disjoint X Y) : counts tag (X∪Y) i=counts tag X i+counts tag Y i := by
      simp only [counts,filter_union,card_union_of_disjoint (dd.mono (filter_subset ..) (filter_subset ..))]
    have := unionCount (P∪D) F disF
    rw [parts,unionCount P D sep] at this
    change n i=a i+b i+w i at this
    omega
  have Psize : P=((G.neighborFinset r).erase s).erase e := by
    ext x
    by_cases xr : x=r <;> simp [P,hq,regular,xr,and_assoc,and_left_comm,and_comm]
  have five : (∑ i,a i)=5 := by
    have h := (card_eq_sum_card_fiberwise (f:=tag) (s:=P) (t:=univ) (by simp)).symm
    change (∑ i,a i)=P.card at h
    rw [Psize,card_erase_of_mem (mem_erase.mpr ⟨es,(G.mem_neighborFinset _ _).mpr re⟩),
      card_erase_of_mem ((G.mem_neighborFinset _ _).mpr rs),G.card_neighborFinset_eq_degree,dr] at h
    exact h
  have exclude (x) (xq : x∈Q) (adj : step 0 (tag x)=true) : ¬G.Adj e x :=
    neighbor_independent G ht (f 0) e x ((G.mem_neighborFinset _ _).mpr ((nz 0).mpr rfl))
      ((G.mem_neighborFinset _ _).mpr ((rep 0 x xq).mpr adj))
  have pRow (x) (xm : x∈P) : G.degree x+nextCount a (tag x)=nextCount n (tag x)+1 := by
    obtain ⟨xq,rx⟩ := mem_filter.mp xm
    have ex := neighbor_independent G ht r e x ((G.mem_neighborFinset _ _).mpr re) ((G.mem_neighborFinset _ _).mpr rx)
    simpa [ex] using (root_row G ht rs er es tag Q hq rel x xq rx).2 (Or.inl ex)
  have dRow (x) (xm : x∈D) : G.degree x+nextCount b (tag x)≤nextCount n (tag x)+1+(if step 0 (tag x) then 0 else 1) ∧
      (step 0 (tag x)=true → G.degree x+nextCount b (tag x)=nextCount n (tag x)+1) := by
    obtain ⟨xq,sx⟩ := mem_filter.mp xm
    have rows := root_row G ht rs.symm es er tag Q swap rel' x xq sx
    by_cases z : step 0 (tag x)=true
    · have ex := exclude x xq z
      have same := rows.2 (Or.inl ex)
      simp only [if_neg ex,add_zero] at same
      exact ⟨by simpa [z] using same.le,fun _ => same⟩
    · refine ⟨?_,fun h => (z h).elim⟩
      have le := rows.1
      change G.degree x+nextCount b (tag x)≤nextCount n (tag x)+1+(if G.Adj e x then 1 else 0) at le
      simp only [if_neg z]; split at le <;> omega
  have ac (i) (nz' : 0<a i) : nextCount n i+1≤8+nextCount a i := by
    obtain ⟨x,xh⟩ := card_pos.mp (show 0<(P.filter (fun x => tag x=i)).card from nz')
    have row := pRow x (mem_filter.mp xh).1
    rw [(mem_filter.mp xh).2] at row
    have := cap x
    omega
  have bc (i) (nz' : 0<b i) (t : step 0 i=true) : nextCount n i+1≤8+nextCount b i := by
    obtain ⟨x,xh⟩ := card_pos.mp (show 0<(D.filter (fun x => tag x=i)).card from nz')
    have row := (dRow x (mem_filter.mp xh).1).2 (by rwa [(mem_filter.mp xh).2])
    rw [(mem_filter.mp xh).2] at row
    have := cap x
    omega
  let lossA i := 8+nextCount a i-(nextCount n i+1)
  let lossB i := 8+nextCount b i-(nextCount n i+1+(if step 0 i then 0 else 1))
  have sumA : (∑ i,a i*lossA i)=∑ x∈P,(8-G.degree x) := by
    rw [show (∑ i,a i*lossA i)=(∑ x∈P,lossA (tag x)) from sum_types tag P lossA]
    exact sum_congr rfl fun x xm => by have := pRow x xm; dsimp [lossA]; omega
  have sumB : (∑ i,b i*lossB i)≤∑ x∈D,(8-G.degree x) := by
    rw [show (∑ i,b i*lossB i)=(∑ x∈D,lossB (tag x)) from sum_types tag D lossB]
    exact sum_le_sum fun x xm => by have := (dRow x xm).1; dsimp [lossB]; omega
  have ab : (∑ i,(a i*lossA i+b i*lossB i))≤1 := by rw [sum_add_distrib]; omega
  have beq : (fun i => n i-(a i+w i))=b := funext (fun i => by have := split i; omega)
  have result := thirteen_side_counts index a five pat start rev
  change counts tag Q=profile 0 k at width
  change counts tag F=residual pat start rev at ww
  change n=profile 0 k at width
  change w=residual pat start rev at ww
  have bv (i) : n i-(a i+w i)=b i := congrFun beq i
  simp only [←width,←ww,bv] at result
  obtain ⟨one,aa,fw,dd⟩ := result ac (by rw [←sumA] at smaller; exact Nat.le_of_add_right_le (Nat.le_of_add_right_le smaller))
    (fun i => by have := split i; omega) bc ab
  change b=![2,0,2,2,0] at dd
  have nn : n=![3,3,4,5,4] := width.trans (one ▸ (by funext i; fin_cases i <;> decide))
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<(P.filter (fun x => tag x=3)).card from show 0<a 3 by rw [aa]; decide)
  have zrow := pRow z (mem_filter.mp zm).1
  rw [(mem_filter.mp zm).2,aa,nn] at zrow
  change G.degree z+2=8+1 at zrow
  have lowZ := single_le_sum (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (mem_filter.mp zm).1
  have de : G.degree e=8 := by have := cap e; omega
  have noD0 (y) (yd : y∈D) (t : tag y=0) : ¬G.Adj e y := by
    intro ey
    obtain ⟨yq,sy⟩ := mem_filter.mp yd
    have h := (root_row G ht rs.symm es er tag Q swap rel' y yq sy).2
      (Or.inr (fun x xq h => exclude x xq (t ▸ h)))
    change G.degree y+nextCount b (tag y)=nextCount n (tag y)+1+(if G.Adj e y then 1 else 0) at h
    rw [t,dd,nn,if_pos ey] at h
    change G.degree y+0=7+1+1 at h
    have := cap y
    omega
  let BF (i : Fin 5) := F.filter fun x => tag x=i
  let BD (i : Fin 5) := D.filter fun x => tag x=i
  have small (i : Fin 5) (hi : i=2 ∨ i=3) : ((BF i).erase (f i)).card=1 := by
    rw [card_erase_of_mem (mem_filter.mpr (fm i))]
    change w i-1=1
    rw [fw]
    rcases hi with rfl|rfl <;> decide
  have extra : ∃ L : Finset V,L.card=1 ∧ ∀ y∈F,G.Adj e y → tag y=2 ∨ tag y=3 → y∈L := by
    by_cases any : ∃ x∈BF 2,G.Adj e x
    · obtain ⟨x,xm,ex⟩ := any
      refine ⟨(BF 2).erase (f 2),small 2 (Or.inl rfl),?_⟩
      intro y yf ey ty
      rcases ty with h|h
      · exact mem_erase.mpr ⟨fun eq => (by decide : (2:Fin 5)≠0) ((nz 2).mp (eq ▸ ey.symm)),mem_filter.mpr ⟨yf,h⟩⟩
      · have xy := (complete x (mem_filter.mp xm).1 y yf).mpr
          (by rw [(mem_filter.mp xm).2,h]; decide)
        exact (neighbor_independent G ht e x y ((G.mem_neighborFinset _ _).mpr ex) ((G.mem_neighborFinset _ _).mpr ey) xy).elim
    · refine ⟨(BF 3).erase (f 3),small 3 (Or.inr rfl),?_⟩
      intro y yf ey ty
      rcases ty with h|h
      · exact (any ⟨y,mem_filter.mpr ⟨yf,h⟩,ey⟩).elim
      · exact mem_erase.mpr ⟨fun eq => (by decide : (3:Fin 5)≠0) ((nz 3).mp (eq ▸ ey.symm)),mem_filter.mpr ⟨yf,h⟩⟩
  obtain ⟨L,lc,extra'⟩ := extra
  let C := ((BD 2∪BD 3)∪BF 0)∪L
  have types : ∀ i : Fin 5, (step 0 i=true → False) → i=0 ∨ i=2 ∨ i=3 := by decide
  have sub : G.neighborFinset e⊆insert r C := by
    intro y ym
    have ey := (G.mem_neighborFinset _ _).mp ym
    by_cases yr : y=r
    · exact mem_insert.mpr (Or.inl yr)
    have ys : y≠s := fun eq => neighbor_independent G ht r e s ((G.mem_neighborFinset _ _).mpr re)
      ((G.mem_neighborFinset _ _).mpr rs) (eq ▸ ey)
    have yq : y∈Q := by simp [hq,regular,yr,ys,ey.ne.symm]
    have ty := types (tag y) fun h => exclude y yq h ey
    refine mem_insert.mpr (Or.inr ?_)
    rcases mem_union.mp (parts ▸ yq) with pd|yf
    · rcases mem_union.mp pd with yp|yd
      · exact (neighbor_independent G ht r e y ((G.mem_neighborFinset _ _).mpr re)
          ((G.mem_neighborFinset _ _).mpr (mem_filter.mp yp).2) ey).elim
      · have tb : y∈BD 2∪BD 3 := by
          rcases ty with t|t|t
          · exact (noD0 y yd t ey).elim
          · exact mem_union_left _ (mem_filter.mpr ⟨yd,t⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨yd,t⟩)
        exact mem_union_left _ (mem_union_left _ tb)
    · rcases ty with t|t
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yf,t⟩))
      · exact mem_union_right _ (extra' y yf ey t)
  have up := card_le_card sub
  rw [G.card_neighborFinset_eq_degree,de] at up
  have ins := card_insert_le r C
  have l1 := card_union_le (BD 2) (BD 3)
  have l2 := card_union_le (BD 2∪BD 3) (BF 0)
  have l3 := card_union_le ((BD 2∪BD 3)∪BF 0) L
  change (BD 2∪BD 3).card≤b 2+b 3 at l1
  change ((BD 2∪BD 3)∪BF 0).card≤(BD 2∪BD 3).card+w 0 at l2
  change C.card≤((BD 2∪BD 3)∪BF 0).card+L.card at l3
  rw [dd] at l1
  rw [fw] at l2
  change (BD 2∪BD 3).card≤2+2 at l1
  change ((BD 2∪BD 3)∪BF 0).card≤(BD 2∪BD 3).card+1 at l2
  omega

private def norm (j : Fin 5) (back : Bool) (t : Fin 5) := if back then j-t else t-j
private def orig (j : Fin 5) (back : Bool) (i : Fin 5) := if back then j-i else j+i
private theorem possible : ∀ j k : Fin 5,j≠k → ∃ back : Bool,norm j back k=1 ∨ norm j back k=2 := by decide
private theorem inverse : ∀ j b i,norm j b (orig j b i)=i ∧ orig j b (norm j b i)=i := by decide
private theorem iso : ∀ j b x y,step (norm j b x) (norm j b y)=step x y := by decide
private theorem normalized : ∀ j k b i,profile j k (orig j b i)=profile 0 (norm j b k) i := by decide
private theorem residual_shift : ∀ j b pat r rev,∃ start back,∀ i,
    residual pat r rev (orig j b i)=residual pat start back i := by decide
private theorem signature : ∀ a b : Fin 5,(∀ i,step i a=step i b) → a=b := by decide
private theorem adjacent_types : ∀ t : Fin 5,step (t-1) t=true ∧ step (t+1) t=true := by decide

private theorem no_one (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (F : Finset V) (hf : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (lab : V → Fin 5) (shape : ∀ x∈F,∀ y∈F,G.Adj x y ↔ step (lab x) (lab y)=true)
    (pat : Bool) (r : Fin 5) (rev : Bool) (ws : counts lab F=residual pat r rev)
    (f : Fin 5 → V) (fm : ∀ i,f i∈F ∧ lab (f i)=i)
    (inj : Function.Injective f) (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) (one : (∑ i,(8-G.degree (f i)))=1) : False := by
  classical
  have covered (x) (ux : ¬G.Adj u x) (vx : ¬G.Adj v x) :
      ∃ a b : Fin 5,a≠b ∧ G.Adj (f a) x ∧ G.Adj (f b) x := by
    have xf : x∈F := by simp [hf,ux,vx]
    let i := lab x
    have touches (k) (h : step k i=true) : G.Adj (f k) x := (shape _ (fm k).1 _ xf).mpr (by simpa only [(fm k).2] using h)
    exact ⟨i-1,i+1,distinct_sides i,touches _ (adjacent_types i).1,touches _ (adjacent_types i).2⟩
  obtain ⟨e,em,j,k,t,jk,_,center,exc,deg,rep,ww,rel⟩ :=
    single_incidence_distinct_indices G sat order mass cap uv du dv f inj away cycle one covered
  let Q := regular u v e
  have ef : e∉F := by rw [hf]; simp only [mem_compl,not_not,mem_union,G.mem_neighborFinset]; exact center
  have fq : F⊆Q := by
    intro x xm
    have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [hf] using xm
    simp only [Q,regular,mem_erase,mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨fun eq => ef (eq ▸ xm),fun eq => no.2 (eq ▸ uv.symm),fun eq => no.1 (eq ▸ uv)⟩
  have agree (x) (xm : x∈F) : t x=lab x := by
    apply signature
    intro i
    have h := (rep i x (fq xm)).symm.trans (shape _ (fm i).1 _ xm)
    rw [(fm i).2] at h
    exact Bool.eq_iff_iff.mpr h
  obtain ⟨b,index⟩ := possible j k jk
  let l := norm j b
  let g := orig j b
  let tag := fun x => l (t x)
  let f' := fun i => f (g i)
  have inv (i) : l (g i)=i := (inverse j b i).1
  have inv' (i) : g (l i)=i := (inverse j b i).2
  have zero : g 0=j := by simp [g,orig]
  have repmem (i) : f' i∈F ∧ tag (f' i)=i := by
    refine ⟨(fm _).1,?_⟩
    change l (t (f (g i)))=i
    rw [agree _ (fm _).1,(fm _).2,inv]
  have low : G.degree (f' (l k))=7 := by
    change G.degree (f (g (l k)))=7
    rw [inv']
    have d := deg k
    rw [if_pos rfl] at d
    omega
  have newExc (i) : G.Adj (f' i) e ↔ i=0 := by
    rw [show f' i=f (g i) from rfl,exc,←zero]
    exact ⟨fun h => (inv i).symm.trans ((congrArg l h).trans (inv 0)),congrArg g⟩
  have newRep (i) (x) (xm : x∈Q) : G.Adj (f' i) x ↔ step i (tag x)=true := by
    rw [show f' i=f (g i) from rfl,rep _ x xm,←iso j b (g i) (t x)]
    change step (l (g i)) (tag x)=true ↔ _
    rw [inv]
  have newRel : relation G u v e tag Q := by
    intro x xm y ym
    simpa only [tag,l,iso] using rel x xm y ym
  have newShape (x) (xm : x∈F) (y) (ym : y∈F) : G.Adj x y ↔ step (tag x) (tag y)=true := by
    simpa only [tag,l,iso,agree x xm,agree y ym] using shape x xm y ym
  have rotate (S : Finset V) (i) : counts tag S i=counts t S (g i) := by
    unfold counts; congr 1; ext x
    have iff : l (t x)=i ↔ t x=g i := ⟨fun h => (inv' _).symm.trans (congrArg g h),fun h => (congrArg l h).trans (inv _)⟩
    simp only [mem_filter,tag,iff]
  have newWidths : counts tag Q=profile 0 (l k) := by
    funext i; rw [show counts tag Q i=counts t Q (g i) from rotate Q i]
    exact (ww (g i)).trans (normalized j k b i)
  obtain ⟨start,back,eqw⟩ := residual_shift j b pat r rev
  have equal : counts t F=counts lab F := by
    funext i; unfold counts; congr 1; ext x
    by_cases xm : x∈F <;> simp_all only [mem_filter,true_and,false_and]
  have newW : counts tag F=residual pat start back := by
    funext i; rw [rotate,equal,ws]; exact eqw i
  have eu : e≠u := fun eq => mem_compl.mp em (eq ▸ by simp)
  have ev : e≠v := fun eq => mem_compl.mp em (eq ▸ by simp)
  rcases center with ue|ve
  · exact rule_out G sat.prop order mass cap uv du dv ue ev Q F rfl hf f' tag (l k) index low
      repmem newExc newRep newRel newShape newWidths pat start back newW
  · have rr : relation G v u e tag Q := by
      intro x xm y ym
      rw [newRel x xm y ym]; tauto
    exact rule_out G sat.prop order mass cap uv.symm dv du ve eu Q F
      (by simp only [Q,regular,pair_comm v u]) (hf.trans (by rw [union_comm])) f' tag (l k) index low
      repmem newExc newRep rr newShape newWidths pat start back newW

/-- Every cyclic transversal of a nonbipartite thirteen-edge residual has
total ambient degree deficit exactly two. In particular none has deficit one. -/
theorem thirteen_transversal_deficit_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    (¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) →
    ∃ label : V → Fin 5,
      (∀ x∈F,∀ y∈F,G.Adj x y ↔ step (label x) (label y)=true) ∧
      (∃ f : Fin 5 → V,∀ i,f i∈F ∧ label (f i)=i) ∧
      ∀ f : Fin 5 → V,(∀ i,f i∈F ∧ label (f i)=i) → (∑ i,(8-G.degree (f i)))=2 := by
  classical
  intro F size no
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨lab,shape,pat,r,rev,ww⟩ := thirteen_two_pentagons G sat.prop F fc size no
  have adj (x) (xm : x∈F) (y) (ym : y∈F) : G.Adj x y ↔ step (lab x) (lab y)=true := by simpa [step] using shape x xm y ym
  have pos : ∀ p r b i,0<residual p r b i := by decide
  have nonempty (i : Fin 5) : ∃ x,x∈F ∧ lab x=i := by
    have h : 0<(F.filter (fun x => lab x=i)).card := by rw [ww]; exact pos pat r rev i
    obtain ⟨x,xm⟩ := card_pos.mp h
    exact ⟨x,mem_filter.mp xm⟩
  choose f0 data0 using nonempty
  refine ⟨lab,adj,⟨f0,data0⟩,?_⟩
  intro f data
  have inj : Function.Injective f := fun {a b} eq => (data a).2.symm.trans ((congrArg lab eq).trans (data b).2)
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [F] using (data i).1
  have cycle (i j) (h : step i j=true) : G.Adj (f i) (f j) := (adj _ (data i).1 _ (data j).1).mpr (by simpa only [(data i).2,(data j).2] using h)
  have near := near_full_pentagon G sat order mass cap uv du dv f inj away cycle
  have different := no_one G sat order mass cap uv du dv F rfl lab adj pat r rev (funext ww) f data inj away cycle
  have lo : 1≤∑ i,(8-G.degree (f i)) := near.2.1
  have hi : (∑ i,(8-G.degree (f i)))≤2 := near.2.2.1
  exact (show (∑ i,(8-G.degree (f i)))=1 ∨ (∑ i,(8-G.degree (f i)))=2 by omega).resolve_left different

#print axioms thirteen_transversal_deficit_two

/-- All central nonroots have degree eight. In the residual the entire
deficit is concentrated in singleton cyclic classes: either one vertex of
degree six or two vertices of degree seven. -/
theorem thirteen_deficient_singletons (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    (¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) →
    ∃ label : V → Fin 5,
      (∀ x∈F,∀ y∈F,G.Adj x y ↔ step (label x) (label y)=true) ∧
      (∀ x,x≠u → x≠v → x∉F → G.degree x=8) ∧
      (∀ x∈F,G.degree x<8 → F.filter (fun y => label y=label x)={x}) ∧
      ((∃ x∈F,G.degree x=6 ∧ ∀ y∈F,y≠x → G.degree y=8) ∨
       (∃ x∈F,∃ y∈F,x≠y ∧ G.degree x=7 ∧ G.degree y=7 ∧ ∀ z∈F,z≠x → z≠y → G.degree z=8)) := by
  classical
  intro F size no
  obtain ⟨lab,shape,⟨f0,h0⟩,all⟩ := thirteen_transversal_deficit_two G sat order mass cap uv du dv size no
  let R : Finset V := {u,v}
  let d (x : V) := 8-G.degree x
  have sep : Disjoint R F := Finset.disjoint_left.mpr (by
    intro x xr xf
    have h : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    simp only [R,mem_insert,mem_singleton] at xr
    rcases xr with rfl|rfl
    · exact h.2 uv.symm
    · exact h.1 uv)
  have volume (f : Fin 5 → V) (data : ∀ i,f i∈F ∧ lab (f i)=i) :
      (∑ z∈univ.image f,d z)=2 := by
    have inj : Function.Injective f := fun {a b} eq => (data a).2.symm.trans ((congrArg lab eq).trans (data b).2)
    rw [sum_image (fun _ _ _ _ eq => inj eq)]
    exact all f data
  have imageSub (f : Fin 5 → V) (data : ∀ i,f i∈F ∧ lab (f i)=i) : univ.image f⊆F := by
    intro z zm
    obtain ⟨i,_,rfl⟩ := mem_image.mp zm
    exact (data i).1
  have outside (f : Fin 5 → V) (data : ∀ i,f i∈F ∧ lab (f i)=i) (x) (xr : x∉R) (xi : x∉univ.image f) : G.degree x=8 := by
    have dis : Disjoint R (insert x (univ.image f)) := Finset.disjoint_left.mpr (by
      intro z h m
      rcases mem_insert.mp m with rfl|im
      · exact xr h
      · exact Finset.disjoint_left.mp sep h (imageSub f data im))
    have budget := nonroot_budget G order mass cap uv du dv _ dis
    change (∑ z∈insert x (univ.image f),d z)≤2 at budget
    rw [sum_insert xi,volume f data] at budget
    have := cap x
    dsimp [d] at budget
    omega
  have single (x) (xf : x∈F) (low : G.degree x<8) : F.filter (fun y => lab y=lab x)={x} := by
    ext y
    constructor
    · intro m
      obtain ⟨yf,eq⟩ := mem_filter.mp m
      apply mem_singleton.mpr
      by_contra yx
      let g (i : Fin 5) := if i=lab x then y else f0 i
      have data (i) : g i∈F ∧ lab (g i)=i := by
        by_cases h : i=lab x
        · simp [g,h,yf,eq]
        · simpa only [g,if_neg h] using h0 i
      have miss : x∉univ.image g := by
        intro p
        obtain ⟨i,_,gi⟩ := mem_image.mp p
        have ix : i=lab x := (data i).2.symm.trans (congrArg lab gi)
        exact yx (by simpa only [g,if_pos ix] using gi)
      have := outside g data x (fun xr => Finset.disjoint_left.mp sep xr xf) miss
      omega
    · intro m
      obtain rfl : y=x := mem_singleton.mp m
      exact mem_filter.mpr ⟨xf,rfl⟩
  refine ⟨lab,shape,?_,single,?_⟩
  · intro x xu xv xf
    exact outside f0 h0 x (by simp [R,xu,xv]) (fun m => xf (imageSub _ h0 m))
  have floor := sum_le_sum_of_subset (f:=d) (imageSub _ h0)
  rw [volume f0 h0] at floor
  have upper := nonroot_budget G order mass cap uv du dv _ sep
  have total : (∑ z∈F,d z)=2 := le_antisymm upper floor
  obtain ⟨x,xf,hx⟩ : ∃ x∈F,d x≠0 := by by_contra! h; have := sum_eq_zero h; omega
  have peel := sum_erase_add F d xf
  rw [total] at peel
  have cost := cap x
  by_cases two : d x=2
  · have zero : (∑ z∈F.erase x,d z)=0 := by omega
    refine Or.inl ⟨x,xf,by dsimp [d] at two; omega,?_⟩
    intro y yf yx
    have h := (sum_eq_zero_iff.mp zero) y (mem_erase.mpr ⟨yx,yf⟩)
    have := cap y
    dsimp [d] at h
    omega
  · have dx : d x=1 := by omega
    have left : (∑ z∈F.erase x,d z)=1 := by omega
    obtain ⟨y,ym,hy⟩ : ∃ y∈F.erase x,d y≠0 := by by_contra! h; have := sum_eq_zero h; omega
    have last := sum_erase_add (F.erase x) d ym
    rw [left] at last
    have dy : d y=1 := by omega
    have zero : (∑ z∈(F.erase x).erase y,d z)=0 := by omega
    refine Or.inr ⟨x,xf,y,(mem_erase.mp ym).2,(mem_erase.mp ym).1.symm,by dsimp [d] at dx; omega,
      by dsimp [d] at dy; have := cap y; omega,?_⟩
    intro z zf zx zy
    have h := (sum_eq_zero_iff.mp zero) z (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,zf⟩⟩)
    have := cap z
    dsimp [d] at h
    omega

#print axioms thirteen_deficient_singletons

end FullCycle
end Erdos23AdjacentNine
