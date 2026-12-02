import FiveFringe

/-! Choose the cheaper orientation on each component of a bipartite
residual. At five residual edges this leaves a total budget of two
for degree deficits and orientation imbalances. An isolated edge then
forces two rectangles which use all but one available missing pair. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ComponentCut
open private mask mask_add mask_disjoint mono loss_on_union neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private NineCover.proper from NineReroot
open private SixCycleCut.nonedge_common from SixCycleCut
open private SixIsolateCut.holes_sum SixIsolateCut.rect from SixIsolateCut
open private SixTailCut.one_block from SixTailCut
open private DenseThirteen.holes from Thirteen
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- For a proper residual colouring, the two root neighbourhoods fix the
-- cost of each residual vertex once its colour has been chosen.
private theorem orientation_lower (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (g : V → Bool) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    (∀ x∈R,∀ y∈R,G.Adj x y → g x≠g y) →
    18≤∑ x∈R,if g x then (mask G A x).card else (mask G B x).card := by
  classical
  intro A B W R ok
  let c (x : V) := if x∈R then g x else decide (x∈A)
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ca (x) (xm : x∈A) : c x=true := by
    have h : x∈W := mem_union_left _ xm
    simp [c,R,h,xm]
  have cb (x) (xm : x∈B) : c x=false := by
    have h : x∈W := mem_union_right _ xm
    have na : x∉A := fun a => Finset.disjoint_left.mp ab a xm
    simp [c,R,h,na]
  have cr (x) (xm : x∈R) : c x=g x := if_pos xm
  have root := NineCover.proper G A B (fun x xm y ym => neighbor_independent G ht u x y xm ym)
    (fun x xm y ym => neighbor_independent G ht v x y xm ym)
  have cw (x) (xm : x∈W) : c x=decide (x∈A) := if_neg (fun h => (mem_compl.mp h) xm)
  have zero (S : Finset V) (proper : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : lossOn G S c=0 := by
    exact sum_eq_zero fun x xm => sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  have zw := zero W (fun x xm y ym h => by rw [cw x xm,cw y ym]; exact root x xm y ym h)
  have zr := zero R (fun x xm y ym h => by rw [cr x xm,cr y ym]; exact ok x xm y ym h)
  have row (x) (xm : x∈R) : (∑ y∈W,mono G c x y)=if g x then (mask G A x).card else (mask G B x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    cases gx : g x
    · change (W.filter _).card=(mask G B x).card
      congr 1; ext y
      by_cases a : y∈A
      · have b : y∉B := Finset.disjoint_left.mp ab a
        simp [mask,b,cr x xm,gx,ca y a]
      · by_cases b : y∈B
        · simp [mask,W,a,b,cr x xm,gx,cb y b]
        · simp [mask,W,a,b]
    · change (W.filter _).card=(mask G A x).card
      congr 1; ext y
      by_cases b : y∈B
      · have a : y∉A := fun h => Finset.disjoint_left.mp ab h b
        simp [mask,a,cr x xm,gx,cb y b]
      · by_cases a : y∈A
        · simp [mask,W,a,b,cr x xm,gx,ca y a]
        · simp [mask,W,a,b]
  have cut := loss_on_union G W R disjoint_compl_right c
  rw [show W∪R=univ from union_compl _,zw,zr,sum_congr rfl row] at cut
  have lb : ¬lossOn G univ c≤34 := fun h => bad ⟨c,h⟩
  omega

/-- With adjacent roots and a six-vertex residual R, let each label
collect any union of residual connected components. For any proper
colouring, the sum of the absolute cost differences between the two
orientations of each label, plus the residual degree deficit and twice
the residual edge count, cannot exceed twelve in a counterexample. -/
theorem component_budget (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι],∀ label : V → ι,∀ g : V → Bool,
    (∀ x∈R,∀ y∈R,G.Adj x y → label x=label y ∧ g x≠g y) →
    let cost (k : ι) (b : Bool) := ∑ x∈R.filter (fun x => label x=k),
      if g x=b then (G.neighborFinset x∩A).card else (G.neighborFinset x∩B).card
    2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+
      (∑ k,Nat.dist (cost k true) (cost k false))≤12 := by
  classical
  intro A B R six bad ι inst di label g proper cost
  let L (x : V) := (mask G A x).card
  let D (x : V) := (mask G B x).card
  let b (k : ι) := decide (cost k true≤cost k false)
  let tint (x : V) := decide (g x=b (label x))
  have ok (x) (xm : x∈R) (y) (ym : y∈R) (xy : G.Adj x y) : tint x≠tint y := by
    obtain ⟨same,ne⟩ := proper x xm y ym xy
    dsimp only [tint]
    rw [same]
    cases hx : g x <;> cases hy : g y <;> cases b (label y) <;> simp_all
  have mincost (k) : cost k (b k)=min (cost k true) (cost k false) := by
    by_cases h : cost k true≤cost k false <;> simp [b,h,Nat.min_def]
  have fiber (t : V → ℕ) : (∑ k,∑ x∈R.filter (fun x => label x=k),t x)=∑ x∈R,t x :=
    Finset.sum_fiberwise R label t
  have opt (k) : (∑ x∈R.filter (fun x => label x=k),if tint x then L x else D x)=cost k (b k) := by
    exact sum_congr rfl fun x xm => by simp only [tint,decide_eq_true_eq,(mem_filter.mp xm).2,L,D,mask]
  have lower := orientation_lower G ht uv bad tint ok
  change 18≤∑ x∈R,if tint x then L x else D x at lower
  have best := fiber (fun x => if tint x then L x else D x)
  simp only [opt,mincost] at best
  have both (k) : cost k true+cost k false=∑ x∈R.filter (fun x => label x=k),(L x+D x) := by
    dsimp only [cost]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => by cases g x <;> simp [L,D,mask,Nat.add_comm]
  have pair (k) : 2*min (cost k true) (cost k false)+Nat.dist (cost k true) (cost k false)=
      cost k true+cost k false := by simp only [Nat.dist]; omega
  have eq := sum_congr (s₁:=(univ : Finset ι)) rfl fun k _ => pair k
  simp only [sum_add_distrib,←mul_sum] at eq
  have total := fiber (fun x => L x+D x)
  simp only [←both,sum_add_distrib] at total
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have vrow (x) : L x+D x+(mask G R x).card+(8-G.degree x)=8 := by
    have h := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at h
    change (G.neighborFinset x∩univ).card=L x+D x+(mask G R x).card at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap x
    omega
  have vol := sum_congr (s₁:=R) rfl fun x _ => vrow x
  have internal : (∑ x∈R,(mask G R x).card)=_ := FiveHighParts.induced_volume G R
  simp only [sum_add_distrib,internal,sum_const,six,Nat.nsmul_eq_mul] at vol
  omega

#print axioms component_budget

-- A rectangle with two distinct rows and columns cannot use just one
-- cell outside two blocks that are disjoint in both coordinates.
omit [Fintype V] in
private theorem almost_two_blocks {L D U U' T T' : Finset V} {H : Finset (V×V)}
    (ls : 2≤L.card) (ds : 2≤D.card) (rows : Disjoint U U') (cols : Disjoint T T')
    (sub : L ×ˢ D⊆H) (one : (H\((U ×ˢ T)∪(U' ×ˢ T'))).card≤1) :
    (L⊆U ∧ D⊆T) ∨ (L⊆U' ∧ D⊆T') := by
  classical
  apply SixTailCut.one_block (card_pos.mp (by omega)) (card_pos.mp (by omega)) rows cols
  rintro ⟨a,b⟩ cell
  by_contra missing
  obtain ⟨al,bd⟩ := mem_product.mp cell
  have another (F : Finset V) (s : 2≤F.card) (z : V) : ∃ y∈F,y≠z := by
    obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp s
    by_cases iz : i=z
    · exact ⟨j,jm,iz ▸ ne.symm⟩
    · exact ⟨i,im,iz⟩
  obtain ⟨a',am,an⟩ := another L ls a
  obtain ⟨b',bm,bn⟩ := another D ds b
  have cover (x y : V) (xm : x∈L) (ym : y∈D) (ne : (x,y)≠(a,b)) :
      (x∈U ∧ y∈T) ∨ (x∈U' ∧ y∈T') := by
    have hit : (x,y)∈(U ×ˢ T)∪(U' ×ˢ T') := by
      by_contra no
      exact ne (card_le_one_iff.mp one (mem_sdiff.mpr ⟨sub (mem_product.mpr ⟨xm,ym⟩),no⟩)
        (mem_sdiff.mpr ⟨sub cell,missing⟩))
    exact (mem_union.mp hit).imp mem_product.mp mem_product.mp
  have left := cover a b' al bm (fun h => bn (congrArg Prod.snd h))
  have down := cover a' b am bd (fun h => an (congrArg Prod.fst h))
  rcases cover a' b' am bm (fun h => an (congrArg Prod.fst h)) with h|h
  · have aU := (left.resolve_right (fun t => Finset.disjoint_left.mp cols h.2 t.2)).1
    have bT := (down.resolve_right (fun t => Finset.disjoint_left.mp rows h.1 t.1)).2
    exact missing (mem_union_left _ (mem_product.mpr ⟨aU,bT⟩))
  · have aU := (left.resolve_left (fun t => Finset.disjoint_left.mp cols t.2 h.2)).1
    have bT := (down.resolve_left (fun t => Finset.disjoint_left.mp rows t.1 h.1)).2
    exact missing (mem_union_right _ (mem_product.mpr ⟨aU,bT⟩))

private theorem endpoint_price {D d f a b c e : ℕ} (du : D≤2) (pay : d+f≤D)
    (deg₁ : a+b+d=7) (deg₂ : c+e+f=7) (p₁ : D+d+2*max a b≤10) (p₂ : D+f+2*max c e≤10)
    (balanced : D+Nat.dist (a+e) (b+c)≤2) (row : a+c≤7) (col : b+e≤7) (area : a*b+c*e+D≤21) :
    D=2 ∧ d+f=D ∧ a*b+c*e=18 := by
  have cert : ∀ (i j k : Fin 3) (x y : Fin 6),
      let i := i.val
      let j := j.val
      let k := k.val
      let x := x.val
      let y := y.val
      let z := 7-j-x
      let w := 7-k-y
      j+k ≤ i → i+j+2*max x z≤10 → i+k+2*max y w≤10 → i+Nat.dist (x+w) (z+y)≤2 →
      x+y≤7 → z+w≤7 → x*z+y*w+i≤21 → i=2 ∧ j+k=i ∧ x*z+y*w=18 := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have ha := Nat.le_max_left a b
  have hc := Nat.le_max_left c e
  have h := cert ⟨D,by omega⟩ ⟨d,by omega⟩ ⟨f,by omega⟩ ⟨a,by omega⟩ ⟨c,by omega⟩
  dsimp only at h
  rw [show 7-d-a=b by omega,show 7-f-c=e by omega] at h
  exact h pay p₁ p₂ balanced row col area

/-- If the five-edge residual of adjacent roots contains an isolated
edge, deleting at most seventeen edges makes the entire graph bipartite. -/
theorem isolated_edge_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 →
    ∀ p∈R,∀ q∈R,G.Adj p q → (G.neighborFinset p∩R).card=1 → (G.neighborFinset q∩R).card=1 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six five p pm q qm pq kp kq
  by_contra bad
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  let d (x : V) := 8-G.degree x
  let D := ∑ x∈R,d x
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let k (x : V) := (mask G R x).card
  let P : Finset V := {p,q}
  let S := R\P
  let tag (x : V) := decide (x∈P)
  have pr : P⊆R := insert_subset pm (singleton_subset_iff.mpr qm)
  have side (x y : V) (ym : y∈R) (edge : G.Adj x y) (one : k x=1) : mask G R x={y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,ym⟩))
    rw [card_singleton]
    exact one.le
  have onlyP := side p q qm pq kp
  have onlyQ := side q p pm pq.symm kq
  have stay (x y : V) (ym : y∈R) (xy : G.Adj x y) (xp : x∈P) : y∈P := by
    have inside : y∈mask G R x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩
    rcases mem_insert.mp xp with rfl|h
    · rw [onlyP,mem_singleton] at inside
      simp [P,inside]
    · obtain rfl := mem_singleton.mp h
      rw [onlyQ,mem_singleton] at inside
      simp [P,inside]
  have ok (x) (xm : x∈R) (y) (ym : y∈R) (xy : G.Adj x y) : tag x=tag y ∧ g x≠g y := by
    exact ⟨by simp only [tag,decide_eq_decide]; exact ⟨stay x y ym xy,stay y x xm xy.symm⟩,proper x xm y ym xy⟩
  have budget := component_budget G sat.prop cap uv six bad tag g ok
  let cost (t s : Bool) := ∑ x∈R.filter (fun x => tag x=t),if g x=s then a x else b x
  change 2*(G.induce (R:Set V)).edgeFinset.card+D+(∑ t,Nat.dist (cost t true) (cost t false))≤12 at budget
  rw [five] at budget
  have part := single_le_sum (s:=(univ : Finset Bool)) (f:=fun t => Nat.dist (cost t true) (cost t false))
    (fun _ _ => Nat.zero_le _) (mem_univ true)
  have gap : D+Nat.dist (a p+b q) (b p+a q)≤2 := by
    have slice : R.filter (fun x => tag x=true)=P := by
      ext x
      simp only [mem_filter,tag,decide_eq_true_eq,and_iff_right_iff_imp]
      exact fun h => pr h
    have both : D+Nat.dist (cost true true) (cost true false)≤2 := by omega
    have colors := proper p pm q qm pq
    dsimp only [cost] at both
    rw [slice] at both
    simp only [P,sum_insert (show p∉({q}:Finset V) by simpa using pq.ne),sum_singleton] at both
    cases hp : g p <;> cases hq : g q <;> simp [hp,hq] at colors both
    · simpa only [Nat.dist_comm] using both
    · exact both
  have capA : A.card≤8 := by simpa [A] using cap u
  have capB : B.card≤8 := by simpa [B] using cap v
  let H := DenseThirteen.holes G A B
  have ident := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at ident
  rw [←SixIsolateCut.holes_sum,five,six] at ident
  have ab64 := Nat.mul_le_mul capA capB
  have holes : H.card+D≤21 := by dsimp only [H]; omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have deg (x) : a x+b x+k x+d x=8 := by
    have t := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at t
    change (G.neighborFinset x∩univ).card=a x+b x+k x at t
    rw [inter_univ,G.card_neighborFinset_eq_degree] at t
    have := cap x
    dsimp only [d]; omega
  have pivot (x) (xm : x∈R) : D+d x+2*max (a x) (b x)≤10 := by
    have fail := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six x xm
      ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ h)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d x+2*max (a x) (b x) at fail
    rw [five] at fail
    omega
  have away (x) (xm : x∈R) : ¬G.Adj x u ∧ ¬G.Adj x v := by
    simpa [R,A,B,G.adj_comm u x,G.adj_comm v x] using xm
  have sides (X : Finset V) (r : V) (rm : r∈X) (sz : X.card≤8) (xp : ¬G.Adj p r) (xq : ¬G.Adj q r) :
      (mask G X p).card+(mask G X q).card≤7 := by
    have avoid (x : V) (nr : ¬G.Adj x r) : mask G X x⊆X.erase r := fun y h => mem_erase.mpr
      ⟨fun eq => nr (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
    have z := card_le_card (union_subset (avoid p xp) (avoid q xq))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop X pq),card_erase_of_mem rm] at z
    omega
  have row := sides A v ((G.mem_neighborFinset _ _).mpr uv) capA (away p pm).2 (away q qm).2
  have col := sides B u ((G.mem_neighborFinset _ _).mpr uv.symm) capB (away p pm).1 (away q qm).1
  let box (x : V) := mask G A x ×ˢ mask G B x
  let E := box p∪box q
  have sub (x) : box x⊆H := SixIsolateCut.rect G sat.prop A B x
  have eh : E⊆H := union_subset (sub p) (sub q)
  have boxes : Disjoint (box p) (box q) := by
    exact Finset.disjoint_left.mpr fun x h j => Finset.disjoint_left.mp (mask_disjoint G sat.prop A pq)
      (mem_product.mp h).1 (mem_product.mp j).1
  have area : E.card=a p*b p+a q*b q := by simp only [E,card_union_of_disjoint boxes,box,card_product,a,b]
  have bound := card_le_card eh
  rw [area] at bound
  have pay := sum_le_sum_of_subset (f:=d) pr
  have pp : p∉({q}:Finset V) := by simpa using pq.ne
  have ppSum (f : V → ℕ) : (∑ x∈P,f x)=f p+f q := by simp [P,pp]
  rw [ppSum] at pay
  change d p+d q≤D at pay
  change k p=1 at kp
  change k q=1 at kq
  have ep := deg p
  have eq := deg q
  obtain ⟨two,paid,size⟩ := endpoint_price (by omega : D≤2) pay (by omega : a p+b p+d p=7)
    (by omega : a q+b q+d q=7) (pivot p pm) (pivot q qm) gap row col (by omega)
  have left : (H\E).card≤1 := by rw [card_sdiff_of_subset eh,area,size]; omega
  have add (f : V → ℕ) : (∑ x∈S,f x)+(f p+f q)=∑ x∈R,f x := by
    rw [←ppSum,show S=R\P from rfl,sum_sdiff pr]
  have clearD : ∑ x∈S,d x=0 := by have h := add d; change _+_=D at h; omega
  have clear (x) (xm : x∈S) : d x=0 :=
    (sum_eq_zero_iff.mp clearD) x xm
  have total : (∑ x∈R,k x)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  have inside := add k
  rw [total,five,kp,kq] at inside
  have four : S.card=4 := by simp only [S,card_sdiff_of_subset pr,P,card_pair pq.ne,six]
  have point : ∃ x∈S,k x≤2 := by
    by_contra! none
    have h := sum_le_sum (s:=S) fun x xm => (show 3≤k x from none x xm)
    rw [sum_const,four,Nat.nsmul_eq_mul] at h
    omega
  obtain ⟨x,xm,small⟩ := point
  obtain ⟨xr,out⟩ := mem_sdiff.mp xm
  have dx := clear x xm
  have ex := deg x
  have px := pivot x xr
  have la := Nat.le_max_left (a x) (b x)
  have lb := Nat.le_max_right (a x) (b x)
  have blocks := almost_two_blocks (by omega : 2≤a x) (by omega : 2≤b x)
    (mask_disjoint G sat.prop A pq) (mask_disjoint G sat.prop B pq) (sub x) left
  have miss (z) (zm : z∈P) : ¬G.Adj z x := fun edge => out (stay z x xr edge zm)
  have conflict (y z : V) (ym : y∈P) (zm : z∈P) (yz : G.Adj y z) (only : mask G R z={y})
      (inc : mask G A x⊆mask G A y ∧ mask G B x⊆mask G B y) : False := by
    obtain ⟨w,zw,xw⟩ := SixCycleCut.nonedge_common G sat (fun h : z=x => out (h ▸ zm)) (miss z zm)
    by_cases wr : w∈R
    · have h : w∈mask G R z := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,wr⟩
      rw [only,mem_singleton] at h
      exact miss y ym (h ▸ xw.symm)
    · have ww : w∈A∪B := by
        by_contra outside
        exact wr (mem_compl.mpr outside)
      have incW : mask G (A∪B) x⊆mask G (A∪B) y := by
        simpa only [mask,inter_union_distrib_left] using union_subset_union inc.1 inc.2
      exact Finset.disjoint_left.mp (mask_disjoint G sat.prop (A∪B) yz)
        (incW (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,ww⟩))
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,ww⟩)
  have pin : p∈P := by simp [P]
  have qin : q∈P := by simp [P]
  exact blocks.elim (conflict p q pin qin pq onlyQ) (conflict q p qin pin pq.symm onlyP)

#print axioms isolated_edge_cut
end Erdos23AdjacentNine.ComponentCut
