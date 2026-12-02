import SevenPairs86

/-! Bipartite cuts for two triples of degree-nine twins at 86 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixBlocks86
open FiveHighParts
open private mono Independent mask mask_add mask_disjoint internal_sum deficit_identity
  shift_into general_cut loss_compl_side neighbor_independent meet_one_side
  FiveHighParts.constant_row FiveHighParts.fp FiveHighParts.fq FiveHighParts.sq FiveHighParts.splitS FiveHighParts.splitR
  FiveHighParts.splitW FiveHighParts.rows FiveHighParts.independentA FiveHighParts.missing_cross
  FiveHighParts.induced_volume from AdjacentNine
open private TwoBlocks86.internal_upper TwoBlocks86.linked TwoBlocks86.link_symm TwoBlocks86.rowDegree TwoBlocks86.bit from TwoBlocks86
open private SevenPairs86.high_switch_budget_86 SevenPairs86.high_pair_balance_86 from SevenPairs86
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

structure Profile : Prop where
  side : B.P.card+B.F.card=9
  otherSide : B.Q.card=B.P.card
  remainder : B.K.card+2=B.F.card
  totalDeficit : deficit G B.F+deficit G B.P+deficit G B.Q+deficit G B.K=10
  commonDegree : deficit G B.F+(∑ z∈B.K, attachments G B.F z)=2*B.F.card
  leftDegree : deficit G B.P+B.crossEdges G+(∑ z∈B.K, attachments G B.P z)=5*B.P.card
  rightDegree : deficit G B.Q+B.crossEdges G+(∑ z∈B.K, attachments G B.Q z)=5*B.Q.card
  localDegree : ∀ z∈B.K, 8-G.degree z+attachments G B.F z+attachments G B.P z+attachments G B.Q z+attachments G B.K z=8
  edgeBalance : 2*B.crossEdges G+16*B.F.card=96+(∑ z∈B.K, attachments G B.K z)+2*deficit G B.K
  leftBudget : deficit G B.P+deficit G B.K+3*(9-2*B.F.card)≤6
  rightBudget : deficit G B.Q+deficit G B.K+3*(9-2*B.F.card)≤6
  dense : 4*B.P.card≤B.crossEdges G+3
  missing : ∀ x, B.crossEdges G+attachments G B.P x*attachments G B.Q x≤B.P.card*B.Q.card
  alongEdge : ∀ x y, G.Adj x y →
    attachments G B.F x+attachments G B.F y≤B.F.card ∧
    attachments G B.P x+attachments G B.P y≤B.P.card ∧
    attachments G B.Q x+attachments G B.Q y≤B.Q.card ∧
    B.crossEdges G+attachments G B.P x*attachments G B.Q x+attachments G B.P y*attachments G B.Q y≤B.P.card*B.Q.card


private theorem profile (ok : B.Valid G 3) (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : Profile G B := by
  classical
  let n (T : Finset V) (x : V) := attachments G T x
  let δ (x : V) := 8-G.degree x
  let D := deficit G
  let e := B.crossEdges G
  let m := B.F.card
  have sep := ok.separate
  have whole : (B.W∪B.A)∪B.K=univ := union_compl _
  have sepK : Disjoint (B.W∪B.A) B.K := disjoint_compl_right
  have asize := card_union_of_disjoint ok.different
  rw [ok.sizeC,ok.sizeD] at asize; change B.A.card=3+3 at asize
  have pc := congrArg card (FiveHighParts.splitS B); rw [card_union_of_disjoint (FiveHighParts.fp B),ok.sizeS] at pc
  have qc := congrArg card (FiveHighParts.splitR B); rw [card_union_of_disjoint (FiveHighParts.fq B),ok.sizeR] at qc
  change m+B.P.card=9 at pc; change m+B.Q.card=9 at qc
  have kc : B.K.card+(3-1)=m := by
    have w := card_union_add_card_inter B.S B.R; rw [ok.sizeS,ok.sizeR] at w; change B.W.card+m=18 at w
    have sz := card_le_univ (B.W∪B.A); rw [order,card_union_of_disjoint sep] at sz
    dsimp only [K]; rw [card_compl,order,card_union_of_disjoint sep]; omega
  have ca (x) : n B.C x=(if x∈B.S then B.C.card else 0) := by
    have eq : mask G B.C x=(if x∈B.S then B.C else ∅) := by
      ext y; by_cases xs : x∈B.S
      · simp only [if_pos xs,mask,mem_inter]; refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
        apply (G.mem_neighborFinset _ _).mpr; apply SimpleGraph.Adj.symm; apply (G.mem_neighborFinset _ _).mp
        rwa [ok.twinsC y hy]
      · simp only [if_neg xs,mask,mem_inter,notMem_empty,iff_false]; rintro ⟨adj,hy⟩
        have h := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
        exact xs (ok.twinsC y hy ▸ h)
    change (mask G B.C x).card=_
    by_cases xs : x∈B.S <;> simp [eq,xs]
  have cb (x) : n B.D x=(if x∈B.R then B.D.card else 0) := by
    have eq : mask G B.D x=(if x∈B.R then B.D else ∅) := by
      ext y; by_cases xr : x∈B.R
      · simp only [if_pos xr,mask,mem_inter]; refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
        apply (G.mem_neighborFinset _ _).mpr; apply SimpleGraph.Adj.symm; apply (G.mem_neighborFinset _ _).mp
        rwa [ok.twinsD y hy]
      · simp only [if_neg xr,mask,mem_inter,notMem_empty,iff_false]; rintro ⟨adj,hy⟩
        have h := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
        exact xr (ok.twinsD y hy ▸ h)
    change (mask G B.D x).card=_
    by_cases xr : x∈B.R <;> simp [eq,xr]
  have splitDeg (x) : G.degree x=n B.F x+n B.P x+n B.Q x+n B.K x+
      (if x∈B.S then 3 else 0)+(if x∈B.R then 3 else 0) := by
    have all := mask_add G x (B.W∪B.A) B.K sepK
    rw [whole,mask_add G x B.W B.A sep,(FiveHighParts.rows G B),A,mask_add G x B.C B.D ok.different] at all
    change (mask G univ x).card=(n B.F x+n B.P x+n B.Q x)+(n B.C x+n B.D x)+n B.K x at all
    rw [ca,cb,ok.sizeC,ok.sizeD] at all
    rw [show (mask G univ x).card=G.degree x by simp [mask]] at all
    omega
  have zero (T : Finset V) (x : V) (no : ∀ y∈T, ¬G.Adj x y) : n T x=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy =>
    no y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have isLow (x) (hx : x∉B.A) : δ x+G.degree x=8 := by
    have ne : G.degree x≠9 := fun d => hx (ok.high.symm ▸ mem_filter.mpr ⟨mem_univ _,d⟩)
    have bound := cap x; dsimp [δ]; omega
  have loW (x) (hx : x∈B.W) : δ x+G.degree x=8 := isLow x (Finset.disjoint_left.mp sep hx)
  have fk (x) (hx : x∈B.F) : δ x+n B.K x=5-3 := by
    obtain ⟨xs,xr⟩ := mem_inter.mp hx
    have h := splitDeg x; rw [if_pos xs,if_pos xr] at h
    have f := zero B.F x (fun y hy => ok.independentS x xs y (mem_inter.mp hy).1)
    have p := zero B.P x (fun y hy => ok.independentS x xs y (mem_sdiff.mp hy).1)
    have q := zero B.Q x (fun y hy => ok.independentR x xr y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_left _ xs); omega
  have pk (x) (hx : x∈B.P) : δ x+n B.Q x+n B.K x=5 := by
    obtain ⟨xs,xr⟩ := mem_sdiff.mp hx
    have h := splitDeg x; rw [if_pos xs,if_neg xr] at h
    have f := zero B.F x (fun y hy => ok.independentS x xs y (mem_inter.mp hy).1)
    have p := zero B.P x (fun y hy => ok.independentS x xs y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_left _ xs); omega
  have qk (x) (hx : x∈B.Q) : δ x+n B.P x+n B.K x=8-3 := by
    obtain ⟨xr,xs⟩ := mem_sdiff.mp hx
    have h := splitDeg x; rw [if_neg xs,if_pos xr] at h
    have f := zero B.F x (fun y hy => ok.independentR x xr y (mem_inter.mp hy).2)
    have q := zero B.Q x (fun y hy => ok.independentR x xr y (mem_sdiff.mp hy).1)
    have l := loW x (mem_union_right _ xr); omega
  have kk (x) (hx : x∈B.K) : δ x+n B.F x+n B.P x+n B.Q x+n B.K x=8 := by
    have out : x∉B.W := fun w => mem_compl.mp hx (mem_union_left _ w)
    have h := splitDeg x
    rw [if_neg (show x∉B.S from fun s => out (mem_union_left _ s)),if_neg (show x∉B.R from fun r => out (mem_union_right _ r))] at h
    have l := isLow x (fun a => mem_compl.mp hx (mem_union_right _ a)); omega
  have switch (T U : Finset V) : (∑ x∈T, n U x)=∑ y∈U, n T y := internal_sum G T U
  have fsum := sum_congr rfl fk; have psum := sum_congr rfl pk; have qsum := sum_congr rfl qk; have ksum := sum_congr rfl kk
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at fsum psum qsum ksum
  rw [switch B.F B.K] at fsum; rw [switch B.P B.Q,switch B.P B.K] at psum; rw [switch B.Q B.K] at qsum
  change D B.F+(∑ x∈B.K, n B.F x)=m*(5-3) at fsum
  change D B.P+e+(∑ x∈B.K, n B.P x)=B.P.card*5 at psum
  change D B.Q+e+(∑ x∈B.K, n B.Q x)=B.Q.card*(8-3) at qsum
  change D B.K+_+_+_+_=B.K.card*8 at ksum
  have wholeDef := deficit_identity G order cap
  dsimp only at wholeDef
  rw [← ok.high,mass,asize] at wholeDef
  have add (U T : Finset V) (d : Disjoint U T) : D (U∪T)=D U+D T := sum_union d
  have allW : D B.W=D B.F+D B.P+D B.Q := by
    rw [← (FiveHighParts.splitW B),add _ _ (FiveHighParts.sq B),← (FiveHighParts.splitS B),add _ _ (FiveHighParts.fp B)]
  have sK : Disjoint B.W B.K := sepK.mono_left subset_union_left
  have compA : B.W∪B.K=B.Aᶜ := by
    ext x; simp only [K,mem_union,mem_compl]; have d : x∈B.W → x∉B.A := fun h => Finset.disjoint_left.mp sep h
    tauto
  change D B.Aᶜ+2*86=176+(3+3) at wholeDef
  rw [← compA,add _ _ sK,allW] at wholeDef
  have total : D B.F+D B.P+D B.Q+D B.K=10 := by omega
  have dense (a b : V) (ac : a∈B.C) (bd : b∈B.D) : 4*B.Q.card≤e+3 := by
    have aDeg : G.degree a=9 := (G.card_neighborFinset_eq_degree a).symm.trans ((congrArg card (ok.twinsC a ac)).trans ok.sizeS)
    have bDeg : G.degree b=9 := (G.card_neighborFinset_eq_degree b).symm.trans ((congrArg card (ok.twinsD b bd)).trans ok.sizeR)
    have ne : G.neighborFinset a≠G.neighborFinset b := by
      intro eq; rw [ok.twinsC a ac,ok.twinsD b bd] at eq
      have sz : B.F.card=9 := by simp [F,eq,ok.sizeR]
      have o := ok.overlap; omega
    have count : (univ.filter fun x => G.degree x=9).card=6 := by rw [← ok.high,asize]
    have h := (SevenPairs86.high_pair_balance_86 G ht order mass cap bad a b aDeg bDeg ne).2.2.2.2.2.1
    rw [count,ok.twinsC a ac,ok.twinsD b bd] at h
    change 8*B.Q.card+_≤6+2*e at h
    omega
  obtain ⟨a,ac⟩ := card_pos.mp (show 0<B.C.card by rw [ok.sizeC]; decide)
  obtain ⟨b,bd⟩ := card_pos.mp (show 0<B.D.card by rw [ok.sizeD]; omega)
  have budget (root : V) (high : G.degree root=9) (U : Finset V) (sub : U⊆(G.neighborFinset root)ᶜ)
      (ia : Independent G U) (degrees : ∀ z∈U, G.degree z=9) (same : ∀ z∈U, (mask G (G.neighborFinset root) z).card=m) :
      U.card*9+D (G.neighborFinset root)ᶜ≤3+3+2*(U.card*m) := by
    have count : (univ.filter fun x => G.degree x=9).card=6 := by rw [← ok.high,asize]
    have h := SevenPairs86.high_switch_budget_86 G ht order mass cap bad root high U sub ia
    rw [count] at h
    change D (G.neighborFinset root)ᶜ+(∑ x∈U,G.degree x)≤6+2*(∑ x∈U,(mask G (G.neighborFinset root) x).card) at h
    rw [sum_congr rfl degrees,sum_congr rfl same,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h
    omega
  have high (z) (hz : z∈B.A) : G.degree z=9 := by rw [ok.high] at hz; exact (mem_filter.mp hz).2
  have compS : B.Q∪B.K⊆B.Sᶜ := by
    intro z hz; exact mem_compl.mpr ((mem_union.mp hz).elim (fun h => (mem_sdiff.mp h).2)
      (fun h s => mem_compl.mp h (mem_union_left _ (mem_union_left _ s))))
  have compR : B.P∪B.K⊆B.Rᶜ := by
    intro z hz; exact mem_compl.mpr ((mem_union.mp hz).elim (fun h => (mem_sdiff.mp h).2)
      (fun h r => mem_compl.mp h (mem_union_left _ (mem_union_right _ r))))
  have sk (T : Finset V) (s : T⊆B.W) : Disjoint T B.K := sK.mono_left s
  have qp := sum_le_sum_of_subset (f:=δ) compS; rw [sum_union (sk B.Q (fun _ h => mem_union_right _ (mem_sdiff.mp h).1))] at qp
  have pq := sum_le_sum_of_subset (f:=δ) compR; rw [sum_union (sk B.P (fun _ h => mem_union_left _ (mem_sdiff.mp h).1))] at pq
  change D B.Q+D B.K≤D B.Sᶜ at qp; change D B.P+D B.K≤D B.Rᶜ at pq
  have sb := budget a (high a (mem_union_left _ ac)) B.D (fun z hz => mem_compl.mpr fun h =>
    Finset.disjoint_left.mp sep (mem_union_left _ (ok.twinsC a ac ▸ h)) (mem_union_right _ hz))
    (fun z hz y hy => (FiveHighParts.independentA G B) ok z (mem_union_right _ hz) y (mem_union_right _ hy))
    (fun z hz => high z (mem_union_right _ hz)) (fun z hz => by
      dsimp only [mask]; rw [ok.twinsD z hz,ok.twinsC a ac,inter_comm]; rfl)
  have rb := budget b (high b (mem_union_right _ bd)) B.C (fun z hz => mem_compl.mpr fun h =>
    Finset.disjoint_left.mp sep (mem_union_right _ (ok.twinsD b bd ▸ h)) (mem_union_left _ hz))
    (fun z hz y hy => (FiveHighParts.independentA G B) ok z (mem_union_left _ hz) y (mem_union_left _ hy))
    (fun z hz => high z (mem_union_left _ hz)) (fun z hz => by
      dsimp only [mask]; rw [ok.twinsC z hz,ok.twinsD b bd]; rfl)
  rw [ok.twinsC a ac,ok.sizeD] at sb; rw [ok.twinsD b bd,ok.sizeC] at rb
  have empty (root : V) (dr : G.degree root=9) : D (G.neighborFinset root)ᶜ≤6 := by
    have count : (univ.filter fun x => G.degree x=9).card=6 := by rw [← ok.high,asize]
    have h := SevenPairs86.high_switch_budget_86 G ht order mass cap bad root dr ∅ (empty_subset _)
      (fun x hx => (notMem_empty _ hx).elim)
    rw [count] at h; simpa only [D,deficit,sum_empty,add_zero,mul_zero] using h
  have ds := empty a (high a (mem_union_left _ ac))
  have dr := empty b (high b (mem_union_right _ bd))
  rw [ok.twinsC a ac] at ds; rw [ok.twinsD b bd] at dr
  have miss := (FiveHighParts.missing_cross G B) ht
  have anti (x y) (xy : G.Adj x y) (T : Finset V) : n T x+n T y≤T.card := by
    have h := card_le_card (show mask G T x∪mask G T y⊆T from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G ht T xy)] at h
  refine ⟨by omega,by omega,kc,total,by simpa only [Nat.mul_comm (5-3)] using fsum,
    by simpa only [Nat.mul_comm 5] using psum,by simpa only [Nat.mul_comm (8-3)] using qsum,kk,?_,?_,?_,?_,fun x => (miss x).1,?_⟩
  · change 2*e+16*m =96+(∑ x∈B.K, n B.K x)+2*D B.K
    omega
  · change D B.P+D B.K+3*(9-2*m)≤6; omega
  · change D B.Q+D B.K+3*(9-2*m)≤6; omega
  · have h := dense a b ac bd; change 4*B.P.card≤e+3; omega
  · intro x y xy; exact ⟨anti x y xy B.F,anti x y xy B.P,anti x y xy B.Q,(miss x).2 y xy⟩

/-- For either color of the common block, minimize the cost at each
residual vertex independently, charging every internal edge as a loss. -/
private theorem greedy (ok : B.Valid G 3) (pSize : B.P.card+B.F.card=9) (qSize : B.Q.card=B.P.card)
    (side : Bool) :
    ∃ color : V → Bool, lossOn G univ color≤2*(G.induce (B.K : Set V)).edgeFinset.card+
      2*(12+∑ t∈B.K,
        min (FiveHighParts.attachments G B.P t+(if side then 0 else FiveHighParts.attachments G B.F t))
            (FiveHighParts.attachments G B.Q t+(if side then FiveHighParts.attachments G B.F t else 0))) := by
  classical
  let n := FiveHighParts.attachments G
  let l (t : V) := n B.P t+(if side then 0 else n B.F t)
  let r (t : V) := n B.Q t+(if side then n B.F t else 0)
  let k (t : V) := decide (r t≤l t)
  have term (t) :
      (if k t=side then 1 else 0)*(G.neighborFinset t∩B.F).card+
      (if k t=false then 1 else 0)*(G.neighborFinset t∩B.P).card+
      (if k t=true then 1 else 0)*(G.neighborFinset t∩B.Q).card=min (l t) (r t) := by
    by_cases choose : r t≤l t
    · rw [min_eq_right choose]; have h : k t=true := decide_eq_true choose
      cases side <;> simp [h,r,n,FiveHighParts.attachments,Nat.add_comm]
    · rw [min_eq_left (by omega : l t≤r t)]; have h : k t=false := decide_eq_false choose
      cases side <;> simp [h,l,n,FiveHighParts.attachments,Nat.add_comm]
  let u := if B.F.card=4 then true else !side
  let v := if B.F.card=4 then false else !side
  obtain ⟨color,e⟩ := B.realize G ok side true u v k
  have fixed : (3*((if u=side then 1 else 0)*B.F.card+(if u=false then 1 else 0)*B.P.card)+
      3*((if v=side then 1 else 0)*B.F.card+(if v=true then 1 else 0)*B.Q.card))=12 := by
    rcases ok.overlap with m|m <;> cases side <;> simp [u,v,m,qSize] <;> omega
  have eq : B.score G side true u v k 3=lossOn G B.K k+
      2*(12+∑ t∈B.K, min (l t) (r t)) := by
    simp only [FiveHighParts.score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,fixed]
  refine ⟨color,?_⟩
  rw [e,eq]; exact Nat.add_le_add_right (TwoBlocks86.internal_upper G B.K k) _

private theorem union_bound (ok : B.Valid G 3) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    18≤B.crossEdges G+(G.induce (B.K : Set V)).edgeFinset.card := by
  classical
  have row (x : V) : (∑ y∈B.K, mono G (fun _ => true) x y)=attachments G B.K x := by
    simpa only [if_true,one_mul,mask,attachments] using FiveHighParts.constant_row G (fun _ => true) B.K true (fun _ _ => rfl) x
  have cost : B.score G false false true true (fun _ => true) 3 =
      (∑ z∈B.K, attachments G B.K z)+2*B.crossEdges G := by
    simp [score,lossOn,row,crossEdges,attachments]
  obtain ⟨c,h⟩ := B.realize G ok false false true true (fun _ => true)
  rw [cost,FiveHighParts.induced_volume] at h
  by_contra! few
  exact bad ⟨c,by omega⟩

/-- If the two triples have five common neighbours then a seventeen-edge cut exists. -/
theorem five_overlap_cut (ok : B.Valid G 3) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (m : B.F.card=5) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  have adm := profile G B ok ht order mass cap bad
  have size : B.K.card=3 := by have := adm.remainder; omega
  have tr : (G.induce (B.K : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn
  have two := tr.card_edgeFinset_le
  have orderK : Fintype.card (B.K : Set V)=3 := by simpa using size
  rw [orderK] at two
  let g := (G.induce (B.K : Set V)).edgeFinset.card
  change g≤2 at two
  let e := B.crossEdges G
  let d := FiveHighParts.deficit G
  let f := FiveHighParts.attachments G B.F
  let p := FiveHighParts.attachments G B.P
  let q := FiveHighParts.attachments G B.Q
  have p4 : B.P.card=4 := by have := adm.side; omega
  have q4 := adm.otherSide.trans p4
  have left := adm.leftBudget; have right := adm.rightBudget
  rw [m] at left right
  change d B.P+d B.K+0≤6 at left
  change d B.Q+d B.K+0≤6 at right
  have balance := adm.edgeBalance
  rw [m,FiveHighParts.induced_volume] at balance
  change 2*e+16*5=96+2*g+2*d B.K at balance
  have hard : 18≤e+g := union_bound G B ok bad
  have dk : d B.K=6 := by omega
  have g2 : g=2 := by omega
  have e16 : e=16 := by omega
  have sf := adm.commonDegree; rw [m] at sf
  change d B.F+(∑ x∈B.K, f x)=2*5 at sf
  have total := adm.totalDeficit; change d B.F+d B.P+d B.Q+d B.K=10 at total
  have sumF : (∑ x∈B.K, f x)=6 := by omega
  have separate (x : V) : p x=0 ∨ q x=0 := by
    have h := adm.missing x; rw [p4,q4] at h
    change e+p x*q x≤4*4 at h
    exact Nat.mul_eq_zero.mp (by omega)
  obtain ⟨c₀,h₀⟩ := greedy G B ok adm.side adm.otherSide false
  obtain ⟨c₁,h₁⟩ := greedy G B ok adm.side adm.otherSide true
  simp only [Bool.false_eq_true,if_false,if_true,add_zero] at h₀ h₁
  change lossOn G univ c₀≤2*g+2*(12+∑ x∈B.K, min (p x+f x) (q x)) at h₀
  change lossOn G univ c₁≤2*g+2*(12+∑ x∈B.K, min (p x) (q x+f x)) at h₁
  have both := sum_le_sum (s:=B.K) (fun x _ => show
      min (p x+f x) (q x)+min (p x) (q x+f x)≤f x by rcases separate x with h|h <;> omega)
  rw [sum_add_distrib,sumF] at both
  have big (c : V → Bool) : 34<lossOn G univ c := by by_contra! h; exact bad ⟨c,h⟩
  have h := big c₀; have i := big c₁; omega

private structure Row where
  f : ℕ
  p : ℕ
  q : ℕ
  d : ℕ



/-- The degree equation determines the common-neighborhood count from the other counts. -/
private def rows (e degree budget : ℕ) : List Row := do
  let p ← List.range 6
  let q ← List.range 6
  let d ← List.range (budget+1)
  let used := p+q+d+degree
  if used≤8 ∧ 8-used≤4 ∧ e+p*q≤25 then
    return ⟨8-used,p,q,d⟩
  else
    failure

private theorem mem_rows {e degree budget : ℕ} (r : Row) (p : r.p≤5) (q : r.q≤5) (d : r.d≤budget)
    (f : r.f≤4) (eq : r.f+r.p+r.q+r.d+degree=8) (rectangle : e+r.p*r.q≤25) :
    r∈rows e degree budget := by
  have used : r.p+r.q+r.d+degree≤8 := by omega
  have rem : 8-(r.p+r.q+r.d+degree)=r.f := by omega
  unfold rows
  apply List.mem_flatMap.mpr
  refine ⟨r.p,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.q,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.d,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [if_pos ⟨used,rem ▸ f,rectangle⟩,rem]
  exact List.mem_singleton.mpr rfl


private abbrev regions (g e d : ℕ) (a b : Row) : Prop :=
  e+a.p+b.p≤25 ∧ e+a.q+b.q≤25 ∧ 25-(e+a.p+b.p)+d≤3 ∧ 25-(e+a.q+b.q)+d≤3 ∧
  a.d+b.d=d ∧ a.f+b.f≤8 ∧ 17≤e ∧
  (g=1 → a.f+b.f≤4 ∧ a.p+b.p≤5 ∧ a.q+b.q≤5 ∧ e+a.p*a.q+b.p*b.q≤25)

private def leftCost (a : Row) := min (a.p+a.f) a.q
private def rightCost (a : Row) := min a.p (a.q+a.f)

private abbrev smallCost (g e : ℕ) (a b : Row) : Prop :=
  e+g≤17 ∨ g+12+leftCost a+leftCost b≤17 ∨ g+12+rightCost a+rightCost b≤17

private def checkPair (g d : ℕ) : Bool :=
  let e := 16+g+d
  let candidates := rows e g d
  candidates.all fun a => candidates.all fun b =>
    decide (regions g e d a b → smallCost g e a b)

private theorem all_cons_of {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x=true) (ht : xs.all f=true) : (x::xs).all f=true := by simp [hx,ht]

private def table0_0 : List Row := [
  ⟨4,0,4,0⟩, ⟨3,0,5,0⟩, ⟨4,1,3,0⟩, ⟨3,1,4,0⟩, ⟨2,1,5,0⟩, ⟨4,2,2,0⟩,
  ⟨3,2,3,0⟩, ⟨2,2,4,0⟩, ⟨4,3,1,0⟩, ⟨3,3,2,0⟩, ⟨2,3,3,0⟩, ⟨4,4,0,0⟩,
  ⟨3,4,1,0⟩, ⟨2,4,2,0⟩, ⟨3,5,0,0⟩, ⟨2,5,1,0⟩]
private theorem rows0_0 : rows 16 0 0=table0_0 := by rfl
private theorem cert0_0 : checkPair 0 0=true := by
  change (rows 16 0 0).all (fun a => (rows 16 0 0).all (fun b =>
    decide (regions 0 16 0 a b → smallCost 0 16 a b)))=true
  rw [rows0_0]
  unfold table0_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table0_1 : List Row := [
  ⟨4,0,3,1⟩, ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨3,0,5,0⟩, ⟨2,0,5,1⟩, ⟨4,1,2,1⟩,
  ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨2,1,5,0⟩, ⟨1,1,5,1⟩,
  ⟨4,2,1,1⟩, ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨3,2,3,0⟩, ⟨2,2,3,1⟩, ⟨2,2,4,0⟩,
  ⟨1,2,4,1⟩, ⟨4,3,0,1⟩, ⟨4,3,1,0⟩, ⟨3,3,1,1⟩, ⟨3,3,2,0⟩, ⟨2,3,2,1⟩,
  ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨3,4,1,0⟩, ⟨2,4,1,1⟩, ⟨2,4,2,0⟩, ⟨1,4,2,1⟩,
  ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨2,5,1,0⟩, ⟨1,5,1,1⟩]
private theorem rows0_1 : rows 17 0 1=table0_1 := by rfl
private theorem cert0_1 : checkPair 0 1=true := by
  change (rows 17 0 1).all (fun a => (rows 17 0 1).all (fun b =>
    decide (regions 0 17 1 a b → smallCost 0 17 a b)))=true
  rw [rows0_1]
  unfold table0_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table0_2 : List Row := [
  ⟨4,0,2,2⟩, ⟨4,0,3,1⟩, ⟨3,0,3,2⟩, ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨2,0,4,2⟩,
  ⟨3,0,5,0⟩, ⟨2,0,5,1⟩, ⟨1,0,5,2⟩, ⟨4,1,1,2⟩, ⟨4,1,2,1⟩, ⟨3,1,2,2⟩,
  ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨2,1,3,2⟩, ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨1,1,4,2⟩,
  ⟨2,1,5,0⟩, ⟨1,1,5,1⟩, ⟨0,1,5,2⟩, ⟨4,2,0,2⟩, ⟨4,2,1,1⟩, ⟨3,2,1,2⟩,
  ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨2,2,2,2⟩, ⟨3,2,3,0⟩, ⟨2,2,3,1⟩, ⟨1,2,3,2⟩,
  ⟨4,3,0,1⟩, ⟨3,3,0,2⟩, ⟨4,3,1,0⟩, ⟨3,3,1,1⟩, ⟨2,3,1,2⟩, ⟨3,3,2,0⟩,
  ⟨2,3,2,1⟩, ⟨1,3,2,2⟩, ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨2,4,0,2⟩, ⟨3,4,1,0⟩,
  ⟨2,4,1,1⟩, ⟨1,4,1,2⟩, ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨1,5,0,2⟩, ⟨2,5,1,0⟩,
  ⟨1,5,1,1⟩, ⟨0,5,1,2⟩]
private theorem rows0_2 : rows 18 0 2=table0_2 := by rfl
private theorem cert0_2 : checkPair 0 2=true := by
  change (rows 18 0 2).all (fun a => (rows 18 0 2).all (fun b =>
    decide (regions 0 18 2 a b → smallCost 0 18 a b)))=true
  rw [rows0_2]
  unfold table0_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table0_3 : List Row := [
  ⟨4,0,1,3⟩, ⟨4,0,2,2⟩, ⟨3,0,2,3⟩, ⟨4,0,3,1⟩, ⟨3,0,3,2⟩, ⟨2,0,3,3⟩,
  ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨2,0,4,2⟩, ⟨1,0,4,3⟩, ⟨3,0,5,0⟩, ⟨2,0,5,1⟩,
  ⟨1,0,5,2⟩, ⟨0,0,5,3⟩, ⟨4,1,0,3⟩, ⟨4,1,1,2⟩, ⟨3,1,1,3⟩, ⟨4,1,2,1⟩,
  ⟨3,1,2,2⟩, ⟨2,1,2,3⟩, ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨2,1,3,2⟩, ⟨1,1,3,3⟩,
  ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨1,1,4,2⟩, ⟨0,1,4,3⟩, ⟨2,1,5,0⟩, ⟨1,1,5,1⟩,
  ⟨0,1,5,2⟩, ⟨4,2,0,2⟩, ⟨3,2,0,3⟩, ⟨4,2,1,1⟩, ⟨3,2,1,2⟩, ⟨2,2,1,3⟩,
  ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨2,2,2,2⟩, ⟨1,2,2,3⟩, ⟨3,2,3,0⟩, ⟨2,2,3,1⟩,
  ⟨1,2,3,2⟩, ⟨0,2,3,3⟩, ⟨4,3,0,1⟩, ⟨3,3,0,2⟩, ⟨2,3,0,3⟩, ⟨4,3,1,0⟩,
  ⟨3,3,1,1⟩, ⟨2,3,1,2⟩, ⟨1,3,1,3⟩, ⟨3,3,2,0⟩, ⟨2,3,2,1⟩, ⟨1,3,2,2⟩,
  ⟨0,3,2,3⟩, ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨2,4,0,2⟩, ⟨1,4,0,3⟩, ⟨3,4,1,0⟩,
  ⟨2,4,1,1⟩, ⟨1,4,1,2⟩, ⟨0,4,1,3⟩, ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨1,5,0,2⟩,
  ⟨0,5,0,3⟩, ⟨2,5,1,0⟩, ⟨1,5,1,1⟩, ⟨0,5,1,2⟩]
private theorem rows0_3 : rows 19 0 3=table0_3 := by rfl
private theorem cert0_3 : checkPair 0 3=true := by
  change (rows 19 0 3).all (fun a => (rows 19 0 3).all (fun b =>
    decide (regions 0 19 3 a b → smallCost 0 19 a b)))=true
  rw [rows0_3]
  unfold table0_3
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table1_0 : List Row := [
  ⟨4,0,3,0⟩, ⟨3,0,4,0⟩, ⟨2,0,5,0⟩, ⟨4,1,2,0⟩, ⟨3,1,3,0⟩, ⟨2,1,4,0⟩,
  ⟨1,1,5,0⟩, ⟨4,2,1,0⟩, ⟨3,2,2,0⟩, ⟨2,2,3,0⟩, ⟨1,2,4,0⟩, ⟨4,3,0,0⟩,
  ⟨3,3,1,0⟩, ⟨2,3,2,0⟩, ⟨3,4,0,0⟩, ⟨2,4,1,0⟩, ⟨1,4,2,0⟩, ⟨2,5,0,0⟩,
  ⟨1,5,1,0⟩]
private theorem rows1_0 : rows 17 1 0=table1_0 := by rfl
private theorem cert1_0 : checkPair 1 0=true := by
  change (rows 17 1 0).all (fun a => (rows 17 1 0).all (fun b =>
    decide (regions 1 17 0 a b → smallCost 1 17 a b)))=true
  rw [rows1_0]
  unfold table1_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table1_1 : List Row := [
  ⟨4,0,2,1⟩, ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨3,0,4,0⟩, ⟨2,0,4,1⟩, ⟨2,0,5,0⟩,
  ⟨1,0,5,1⟩, ⟨4,1,1,1⟩, ⟨4,1,2,0⟩, ⟨3,1,2,1⟩, ⟨3,1,3,0⟩, ⟨2,1,3,1⟩,
  ⟨2,1,4,0⟩, ⟨1,1,4,1⟩, ⟨1,1,5,0⟩, ⟨0,1,5,1⟩, ⟨4,2,0,1⟩, ⟨4,2,1,0⟩,
  ⟨3,2,1,1⟩, ⟨3,2,2,0⟩, ⟨2,2,2,1⟩, ⟨2,2,3,0⟩, ⟨1,2,3,1⟩, ⟨4,3,0,0⟩,
  ⟨3,3,0,1⟩, ⟨3,3,1,0⟩, ⟨2,3,1,1⟩, ⟨2,3,2,0⟩, ⟨1,3,2,1⟩, ⟨3,4,0,0⟩,
  ⟨2,4,0,1⟩, ⟨2,4,1,0⟩, ⟨1,4,1,1⟩, ⟨2,5,0,0⟩, ⟨1,5,0,1⟩, ⟨1,5,1,0⟩,
  ⟨0,5,1,1⟩]
private theorem rows1_1 : rows 18 1 1=table1_1 := by rfl
private theorem cert1_1 : checkPair 1 1=true := by
  change (rows 18 1 1).all (fun a => (rows 18 1 1).all (fun b =>
    decide (regions 1 18 1 a b → smallCost 1 18 a b)))=true
  rw [rows1_1]
  unfold table1_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table1_2 : List Row := [
  ⟨4,0,1,2⟩, ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩,
  ⟨3,0,4,0⟩, ⟨2,0,4,1⟩, ⟨1,0,4,2⟩, ⟨2,0,5,0⟩, ⟨1,0,5,1⟩, ⟨0,0,5,2⟩,
  ⟨4,1,0,2⟩, ⟨4,1,1,1⟩, ⟨3,1,1,2⟩, ⟨4,1,2,0⟩, ⟨3,1,2,1⟩, ⟨2,1,2,2⟩,
  ⟨3,1,3,0⟩, ⟨2,1,3,1⟩, ⟨1,1,3,2⟩, ⟨2,1,4,0⟩, ⟨1,1,4,1⟩, ⟨0,1,4,2⟩,
  ⟨1,1,5,0⟩, ⟨0,1,5,1⟩, ⟨4,2,0,1⟩, ⟨3,2,0,2⟩, ⟨4,2,1,0⟩, ⟨3,2,1,1⟩,
  ⟨2,2,1,2⟩, ⟨3,2,2,0⟩, ⟨2,2,2,1⟩, ⟨1,2,2,2⟩, ⟨2,2,3,0⟩, ⟨1,2,3,1⟩,
  ⟨0,2,3,2⟩, ⟨4,3,0,0⟩, ⟨3,3,0,1⟩, ⟨2,3,0,2⟩, ⟨3,3,1,0⟩, ⟨2,3,1,1⟩,
  ⟨1,3,1,2⟩, ⟨2,3,2,0⟩, ⟨1,3,2,1⟩, ⟨0,3,2,2⟩, ⟨3,4,0,0⟩, ⟨2,4,0,1⟩,
  ⟨1,4,0,2⟩, ⟨2,4,1,0⟩, ⟨1,4,1,1⟩, ⟨0,4,1,2⟩, ⟨2,5,0,0⟩, ⟨1,5,0,1⟩,
  ⟨0,5,0,2⟩, ⟨1,5,1,0⟩, ⟨0,5,1,1⟩]
private theorem rows1_2 : rows 19 1 2=table1_2 := by rfl
private theorem cert1_2 : checkPair 1 2=true := by
  change (rows 19 1 2).all (fun a => (rows 19 1 2).all (fun b =>
    decide (regions 1 19 2 a b → smallCost 1 19 a b)))=true
  rw [rows1_2]
  unfold table1_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private def table1_3 : List Row := [
  ⟨4,0,0,3⟩, ⟨4,0,1,2⟩, ⟨3,0,1,3⟩, ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨2,0,2,3⟩,
  ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩, ⟨1,0,3,3⟩, ⟨3,0,4,0⟩, ⟨2,0,4,1⟩,
  ⟨1,0,4,2⟩, ⟨0,0,4,3⟩, ⟨2,0,5,0⟩, ⟨1,0,5,1⟩, ⟨0,0,5,2⟩, ⟨4,1,0,2⟩,
  ⟨3,1,0,3⟩, ⟨4,1,1,1⟩, ⟨3,1,1,2⟩, ⟨2,1,1,3⟩, ⟨4,1,2,0⟩, ⟨3,1,2,1⟩,
  ⟨2,1,2,2⟩, ⟨1,1,2,3⟩, ⟨3,1,3,0⟩, ⟨2,1,3,1⟩, ⟨1,1,3,2⟩, ⟨0,1,3,3⟩,
  ⟨2,1,4,0⟩, ⟨1,1,4,1⟩, ⟨0,1,4,2⟩, ⟨1,1,5,0⟩, ⟨0,1,5,1⟩, ⟨4,2,0,1⟩,
  ⟨3,2,0,2⟩, ⟨2,2,0,3⟩, ⟨4,2,1,0⟩, ⟨3,2,1,1⟩, ⟨2,2,1,2⟩, ⟨1,2,1,3⟩,
  ⟨3,2,2,0⟩, ⟨2,2,2,1⟩, ⟨1,2,2,2⟩, ⟨0,2,2,3⟩, ⟨4,3,0,0⟩, ⟨3,3,0,1⟩,
  ⟨2,3,0,2⟩, ⟨1,3,0,3⟩, ⟨3,3,1,0⟩, ⟨2,3,1,1⟩, ⟨1,3,1,2⟩, ⟨0,3,1,3⟩,
  ⟨3,4,0,0⟩, ⟨2,4,0,1⟩, ⟨1,4,0,2⟩, ⟨0,4,0,3⟩, ⟨2,4,1,0⟩, ⟨1,4,1,1⟩,
  ⟨0,4,1,2⟩, ⟨2,5,0,0⟩, ⟨1,5,0,1⟩, ⟨0,5,0,2⟩, ⟨1,5,1,0⟩, ⟨0,5,1,1⟩]
private theorem rows1_3 : rows 20 1 3=table1_3 := by rfl
private theorem cert1_3 : checkPair 1 3=true := by
  change (rows 20 1 3).all (fun a => (rows 20 1 3).all (fun b =>
    decide (regions 1 20 3 a b → smallCost 1 20 a b)))=true
  rw [rows1_3]
  unfold table1_3
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem pair_certificate (g d : ℕ) (hg : g≤1) (hd : d≤3) : checkPair g d=true := by
  interval_cases g <;> interval_cases d
  · exact cert0_0
  · exact cert0_1
  · exact cert0_2
  · exact cert0_3
  · exact cert1_0
  · exact cert1_1
  · exact cert1_2
  · exact cert1_3

private noncomputable def row (x : V) : Row :=
  ⟨attachments G B.F x,attachments G B.P x,attachments G B.Q x,8-G.degree x⟩

/-- Two triples with four common neighbours leave two residual vertices. Their
degree equations and triangle-free rectangle bounds force one of three cuts. -/
theorem four_overlap_cut (ok : B.Valid G 3) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (m : B.F.card=4) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  have adm := profile G B ok ht order mass cap bad
  have size : B.K.card=2 := by have := adm.remainder; omega
  obtain ⟨x,y,xy,parts⟩ := Finset.card_eq_two.mp size
  have sum2 (h : V → ℕ) : (∑ t∈B.K,h t)=h x+h y := by rw [parts]; simp [xy]
  have hx : x∈B.K := parts ▸ by simp
  have hy : y∈B.K := parts ▸ by simp
  let g := (G.induce (B.K : Set V)).edgeFinset.card
  let d := deficit G B.K
  let e := B.crossEdges G
  let r := row G B
  have perX : attachments G B.K x=TwoBlocks86.bit (TwoBlocks86.linked G x y) := by
    rw [TwoBlocks86.rowDegree,sum2]; simp [TwoBlocks86.bit,TwoBlocks86.linked]
  have perY : attachments G B.K y=TwoBlocks86.bit (TwoBlocks86.linked G x y) := by
    rw [TwoBlocks86.rowDegree,sum2,TwoBlocks86.link_symm G x y]; simp [TwoBlocks86.bit,TwoBlocks86.linked]
  have vol := FiveHighParts.induced_volume G B.K
  rw [sum2,perX,perY] at vol
  change _+_=2*g at vol
  have val : TwoBlocks86.bit (TwoBlocks86.linked G x y)=g := by omega
  have g1 : g≤1 := by rw [←val]; cases TwoBlocks86.linked G x y <;> decide
  have p5 : B.P.card=5 := by have := adm.side; omega
  have q5 := adm.otherSide.trans p5
  have lp := adm.leftBudget; have lq := adm.rightBudget
  rw [m] at lp lq
  change deficit G B.P+d+3≤6 at lp
  change deficit G B.Q+d+3≤6 at lq
  have d3 : d≤3 := by omega
  have balance := adm.edgeBalance
  rw [m,FiveHighParts.induced_volume] at balance
  change 2*e+16*4=96+2*g+2*d at balance
  have edgeCount : e=16+g+d := by omega
  have dsum : (r x).d+(r y).d=d := (sum2 (fun t => 8-G.degree t)).symm
  have mem (z : V) (hz : z∈B.K) (gz : attachments G B.K z=g) (dz : (r z).d≤d) : r z∈rows e g d := by
    have bound (T : Finset V) : attachments G T z≤T.card := card_le_card inter_subset_right
    have deg := adm.localDegree z hz
    rw [gz] at deg
    change (r z).d+(r z).f+(r z).p+(r z).q+g=8 at deg
    have miss := adm.missing z; rw [p5,q5] at miss
    exact mem_rows _ ((bound B.P).trans p5.le) ((bound B.Q).trans q5.le) dz ((bound B.F).trans m.le)
      (by omega) miss
  have ra := mem x hx (perX.trans val) (by omega)
  have rb := mem y hy (perY.trans val) (by omega)
  have p := adm.leftDegree; rw [sum2,p5] at p
  have q := adm.rightDegree; rw [sum2,q5] at q
  have f := adm.commonDegree; rw [sum2,m] at f
  change deficit G B.P+e+((r x).p+(r y).p)=5*5 at p
  change deficit G B.Q+e+((r x).q+(r y).q)=5*5 at q
  change deficit G B.F+((r x).f+(r y).f)=2*4 at f
  have dense := adm.dense; rw [p5] at dense; change 4*5≤e+3 at dense
  have edge (h : g=1) : G.Adj x y := by
    by_contra no
    simp [TwoBlocks86.bit,TwoBlocks86.linked,no,h] at val
  have valid : regions g e d (r x) (r y) := by
    refine ⟨by omega,by omega,by omega,by omega,dsum,by omega,by omega,?_⟩
    intro h; have sep := adm.alongEdge x y (edge h)
    rw [m,p5,q5] at sep
    exact sep
  have cert := pair_certificate g d g1 d3
  unfold checkPair at cert; dsimp only at cert; rw [←edgeCount] at cert
  have best := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _ ra) _ rb)) valid
  have hard : 18≤e+g := union_bound G B ok bad
  obtain ⟨c₀,h₀⟩ := greedy G B ok adm.side adm.otherSide false
  obtain ⟨c₁,h₁⟩ := greedy G B ok adm.side adm.otherSide true
  simp only [Bool.false_eq_true,if_false,if_true,add_zero,sum2] at h₀ h₁
  change lossOn G univ c₀≤2*g+2*(12+(leftCost (r x)+leftCost (r y))) at h₀
  change lossOn G univ c₁≤2*g+2*(12+(rightCost (r x)+rightCost (r y))) at h₁
  rcases best with h|h|h
  · omega
  · exact bad ⟨c₀,by omega⟩
  · exact bad ⟨c₁,by omega⟩

/-- A six-high obstruction at 86 edges has two degree-nine neighbourhoods meeting in six or eight vertices. -/
theorem close_pair (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ a b, G.degree a=9 ∧ G.degree b=9 ∧
      ((G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) := by
  classical
  let A := univ.filter fun x => G.degree x=9
  let N := G.neighborFinset
  let C (a : V) := A.filter fun b => N b=N a
  rcases SevenPairs86.six_alternatives G ht order mass cap six bad with ⟨a,ha,b,hb,h⟩|⟨a,ha,b,hb,ne,three,two,cover,overlap⟩
  · exact ⟨a,b,(mem_filter.mp ha).2,(mem_filter.mp hb).2,h⟩
  let B : FiveHighParts V := ⟨N a,N b,C a,C b⟩
  have eq : B.A=A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x hx
    exact (cover x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have ia := (obstruction_profile G ht order cap bad).1
  have ok : B.Valid G 3 := by
    refine ⟨(fun x hx y hy => neighbor_independent G ht a x y hx hy),
      (fun x hx y hy => neighbor_independent G ht b x y hx hy),?_,?_,(fun x hx => (mem_filter.mp hx).2),
      (fun x hx => (mem_filter.mp hx).2),three,two,?_,?_,overlap,eq⟩
    · rw [eq]; exact Finset.disjoint_left.mpr fun x h hx => (mem_union.mp h).elim
        (fun s => ia a ha x hx ((G.mem_neighborFinset _ _).mp s)) (fun r => ia b hb x hx ((G.mem_neighborFinset _ _).mp r))
    · exact Finset.disjoint_left.mpr fun x hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    · exact (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
    · exact (G.card_neighborFinset_eq_degree b).trans (mem_filter.mp hb).2
  rcases ok.overlap with four|five
  · exact (bad (four_overlap_cut G B ok ht order mass cap four)).elim
  · exact (bad (five_overlap_cut G B ok ht order mass cap five)).elim

/-- For either close pair, the edges inside the residual low set and its
edges to the high set have a fixed total. Each residual low vertex has
degree eight and at least four neighbours in the union of the root neighbourhoods. -/
theorem residual_counts (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    let K := Aᶜ\W
    let m := (G.neighborFinset a∩G.neighborFinset b).card
    let g := (G.induce (K : Set V)).edgeFinset.card
    let h := ∑ i∈A,(G.neighborFinset i∩K).card
    K.card+2=m ∧ h+g+7=4*K.card ∧ 4*K.card≤14+h ∧
      (∀ k∈K,G.degree k=8 ∧ 4≤(G.neighborFinset k∩W).card) ∧
      (∀ i∈A,5≤(G.neighborFinset i∩W).card) := by
  classical
  intro A W K m g h
  let n (x : V) := (mask G W x).card
  have deg (i) (hi : i∈A) : G.degree i=9 := (mem_filter.mp hi).2
  have ia := (obstruction_profile G ht order cap bad).1
  have low (i) (di : G.degree i=9) : G.neighborFinset i⊆Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia i (mem_filter.mpr ⟨mem_univ _,di⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (low a da) (low b db)
  have size : K.card+2=m := by
    have cnt := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db] at cnt
    change W.card+m=18 at cnt
    have lim := card_le_card wl; rw [card_compl,order,show A.card=6 from six] at lim
    change (Aᶜ\W).card+2=m
    rw [card_sdiff_of_subset wl,card_compl,order,show A.card=6 from six]; omega
  have parts : Wᶜ=A∪K := by
    ext x
    have off (ax : x∈A) : x∉W := fun hw => mem_compl.mp (wl hw) ax
    simp only [K,mem_sdiff,mem_union,mem_compl]; tauto
  have dis : Disjoint A K := disjoint_left.mpr fun _ hi hk => mem_compl.mp (mem_sdiff.mp hk).1 hi
  have known := SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a b da db close
  let cost := lossOn G univ (fun x => decide (x∈W))
  have cost36 : cost=36 := known.2.2
  have tally := general_cut G Wᶜ
  rw [loss_compl_side,mass] at tally
  simp only [sdiff_eq_inter_compl,compl_compl] at tally
  change cost+2*(∑ x∈Wᶜ,n x)=2*86 at tally
  rw [parts,sum_union dis] at tally
  have single (x : V) (ox : x∉W) : G.degree x≤2*n x := by
    have disj : Disjoint W {x} := disjoint_left.mpr fun _ hx one => ox (mem_singleton.mp one ▸ hx)
    have ind : Independent G {x} := fun i hi j hj => by
      rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
    have shift := shift_into G W {x} disj ind
    simp only [sum_singleton] at shift
    change lossOn G univ (fun i => decide (i∈W∪{x}))+2*G.degree x=cost+4*n x at shift
    have lower : 34<lossOn G univ (fun i => decide (i∈W∪{x})) := by by_contra! z; exact bad ⟨_,z⟩
    omega
  have kdeg (k) (hk : k∈K) : G.degree k=8 := by
    have u := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _)
      (mem_compl.mpr (mem_sdiff.mp hk).2 : k∈Wᶜ)
    have z : (∑ y∈Wᶜ,(8-G.degree y))=0 := known.2.1
    have ne : G.degree k≠9 := fun e => mem_compl.mp (mem_sdiff.mp hk).1 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have mx := cap k; omega
  have k4 (k) (hk : k∈K) : 4≤n k := by have := single k (mem_sdiff.mp hk).2; rw [kdeg k hk] at this; omega
  have cover : W∪K=Aᶜ := union_sdiff_of_subset wl
  have dw : Disjoint W K := disjoint_left.mpr fun _ hw hk => (mem_sdiff.mp hk).2 hw
  have highRow (i) (hi : i∈A) : n i+(mask G K i).card=9 := by
    have sum := mask_add G i W K dw
    rw [cover,show mask G Aᶜ i=G.neighborFinset i from inter_eq_left.mpr (low i (deg i hi)),
      G.card_neighborFinset_eq_degree,deg i hi] at sum
    exact sum.symm
  have highSum := sum_congr (s₁:=A) rfl highRow
  rw [sum_add_distrib,sum_const,show A.card=6 from six,Nat.nsmul_eq_mul] at highSum
  change (∑ i∈A,n i)+h=6*9 at highSum
  have crossing : (∑ k∈K,n k)=14+h := by omega
  have lowRow (k) (hk : k∈K) : n k+(mask G A k).card+(mask G K k).card=8 := by
    have t := mask_add G k W Wᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ k).card=G.degree k by simp [mask],parts,mask_add G k A K dis,kdeg k hk] at t
    change 8=n k+((mask G A k).card+(mask G K k).card) at t
    omega
  have lowSum := sum_congr (s₁:=K) rfl lowRow
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,crossing,internal_sum G K A] at lowSum
  have vol := FiveHighParts.induced_volume G K
  change (∑ k∈K,(mask G K k).card)=2*g at vol
  change 14+h+h+(∑ k∈K,(mask G K k).card)=K.card*8 at lowSum
  have many := sum_le_sum (s:=K) k4
  rw [sum_const,Nat.nsmul_eq_mul,crossing] at many
  refine ⟨size,by omega,by omega,fun k hk => ⟨kdeg k hk,k4 k hk⟩,?_⟩
  intro i hi
  have bound := single i (fun w => mem_compl.mp (wl w) hi)
  rw [deg i hi] at bound; change 5≤n i; omega

/-- If a six-point overlap has a third high neighbourhood meeting each root
in at most five points, all four residual low vertices belong to that third
neighbourhood. In particular they induce the empty graph. -/
theorem six_overlap_far_root (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b c : V) (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9)
    (overlap : (G.neighborFinset a∩G.neighborFinset b).card=6)
    (ac : (G.neighborFinset a∩G.neighborFinset c).card≤5)
    (bc : (G.neighborFinset b∩G.neighborFinset c).card≤5) :
    let A := univ.filter fun i => G.degree i=9
    let W := G.neighborFinset a∪G.neighborFinset b
    let K := Aᶜ\W
    K.card=4 ∧ K⊆G.neighborFinset c ∧ (G.neighborFinset c∩W).card=5 ∧
      ∀ x∈K,∀ y∈K,¬G.Adj x y := by
  classical
  intro A W K
  let N (i : V) := G.neighborFinset i
  have bounds := residual_counts G ht order mass cap six bad a b da db (Or.inl overlap)
  have size := bounds.1
  rw [overlap] at size
  change K.card+2=6 at size
  have ind (i : V) : Independent G (N i) := fun x hx y hy => neighbor_independent G ht i x y hx hy
  have complete := (SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a b da db (Or.inl overlap)).1
  have side := meet_one_side G (N a) (N b) (N c) (ind c) complete
  have mono (S : Finset V) (incl : N c∩W⊆S) : (N c∩W).card≤(S∩N c).card :=
    card_le_card fun _ h => mem_inter.mpr ⟨incl h,(mem_inter.mp h).1⟩
  have upper : (N c∩W).card≤5 := side.elim (fun h => (mono _ h).trans ac) (fun h => (mono _ h).trans bc)
  have ia := (obstruction_profile G ht order cap bad).1
  have low (i) (h : G.degree i=9) : N i⊆Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia i (mem_filter.mpr ⟨mem_univ _,h⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have wl : W⊆Aᶜ := union_subset (low a da) (low b db)
  have cover : W∪K=Aᶜ := union_sdiff_of_subset wl
  have dw : Disjoint W K := disjoint_left.mpr fun _ hw hk => (mem_sdiff.mp hk).2 hw
  have split := mask_add G c W K dw
  rw [cover,show mask G Aᶜ c=N c from inter_eq_left.mpr (low c dc)] at split
  change (N c).card=(N c∩W).card+(N c∩K).card at split
  rw [show (N c).card=9 from (G.card_neighborFinset_eq_degree c).trans dc] at split
  have small := card_le_card (show N c∩K⊆K from inter_subset_right)
  have all := eq_of_subset_of_card_le (show N c∩K⊆K from inter_subset_right) (by omega)
  have inside : K⊆N c := fun _ hk => (mem_inter.mp (all.ge hk)).1
  have five : (N c∩W).card=5 := by omega
  exact ⟨by omega,inside,five,fun x hx y hy => ind c x (inside hx) y (inside hy)⟩

#print axioms four_overlap_cut
#print axioms five_overlap_cut
#print axioms close_pair
#print axioms residual_counts
#print axioms six_overlap_far_root
end Erdos23AdjacentNine.SixBlocks86
