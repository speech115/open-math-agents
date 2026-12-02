import FourTypes86

/-! Bipartite cuts for a triple and a pair of degree-nine twins at 86 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoBlocks86
open FiveHighParts
open private mono Independent mask mask_add mask_disjoint internal_sum deficit_identity
  FiveHighParts.constant_row FiveHighParts.fp FiveHighParts.fq FiveHighParts.sq FiveHighParts.splitS FiveHighParts.splitR
  FiveHighParts.splitW FiveHighParts.rows FiveHighParts.independentA FiveHighParts.missing_cross
  FiveHighParts.induced_volume from AdjacentNine
open private FiveHigh86.root_budget FiveHigh86.pair_budget from FiveHigh86
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

structure Profile : Prop where
  side : B.P.card+B.F.card=9
  otherSide : B.Q.card=B.P.card
  remainder : B.K.card+1=B.F.card
  totalDeficit : deficit G B.F+deficit G B.P+deficit G B.Q+deficit G B.K=9
  commonDegree : deficit G B.F+(∑ z∈B.K, attachments G B.F z)=3*B.F.card
  leftDegree : deficit G B.P+B.crossEdges G+(∑ z∈B.K, attachments G B.P z)=5*B.P.card
  rightDegree : deficit G B.Q+B.crossEdges G+(∑ z∈B.K, attachments G B.Q z)=6*B.Q.card
  localDegree : ∀ z∈B.K, 8-G.degree z+attachments G B.F z+attachments G B.P z+attachments G B.Q z+attachments G B.K z=8
  edgeBalance : 2*B.crossEdges G+16*B.F.card=98+(∑ z∈B.K, attachments G B.K z)+2*deficit G B.K
  leftBudget : deficit G B.P+deficit G B.K+3*(9-2*B.F.card)≤5
  rightBudget : deficit G B.Q+deficit G B.K+2*(9-2*B.F.card)≤5
  dense : 4*B.P.card≤B.crossEdges G+2
  missing : ∀ x, B.crossEdges G+attachments G B.P x*attachments G B.Q x≤B.P.card*B.Q.card
  alongEdge : ∀ x y, G.Adj x y →
    attachments G B.F x+attachments G B.F y≤B.F.card ∧
    attachments G B.P x+attachments G B.P y≤B.P.card ∧
    attachments G B.Q x+attachments G B.Q y≤B.Q.card ∧
    B.crossEdges G+attachments G B.P x*attachments G B.Q x+attachments G B.P y*attachments G B.Q y≤B.P.card*B.Q.card


private theorem profile (ok : B.Valid G) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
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
  rw [ok.sizeC,ok.sizeD] at asize; change B.A.card=3+2 at asize
  have pc := congrArg card (FiveHighParts.splitS B); rw [card_union_of_disjoint (FiveHighParts.fp B),ok.sizeS] at pc
  have qc := congrArg card (FiveHighParts.splitR B); rw [card_union_of_disjoint (FiveHighParts.fq B),ok.sizeR] at qc
  change m+B.P.card=9 at pc; change m+B.Q.card=9 at qc
  have kc : B.K.card+(2-1)=m := by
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
      (if x∈B.S then 3 else 0)+(if x∈B.R then 2 else 0) := by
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
  have fk (x) (hx : x∈B.F) : δ x+n B.K x=5-2 := by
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
  have qk (x) (hx : x∈B.Q) : δ x+n B.P x+n B.K x=8-2 := by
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
  change D B.F+(∑ x∈B.K, n B.F x)=m*(5-2) at fsum
  change D B.P+e+(∑ x∈B.K, n B.P x)=B.P.card*5 at psum
  change D B.Q+e+(∑ x∈B.K, n B.Q x)=B.Q.card*(8-2) at qsum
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
  change D B.Aᶜ+2*86=176+(3+2) at wholeDef
  rw [← compA,add _ _ sK,allW] at wholeDef
  have total : D B.F+D B.P+D B.Q+D B.K=9 := by omega
  have dense (a b : V) (ac : a∈B.C) (bd : b∈B.D) : 4*B.Q.card≤e+2 := by
    have aDeg : G.degree a=9 := (G.card_neighborFinset_eq_degree a).symm.trans ((congrArg card (ok.twinsC a ac)).trans ok.sizeS)
    have bDeg : G.degree b=9 := (G.card_neighborFinset_eq_degree b).symm.trans ((congrArg card (ok.twinsD b bd)).trans ok.sizeR)
    have ne : G.neighborFinset a≠G.neighborFinset b := by
      intro eq; rw [ok.twinsC a ac,ok.twinsD b bd] at eq
      have sz : B.F.card=9 := by simp [F,eq,ok.sizeR]
      have o := ok.overlap; omega
    have count : (univ.filter fun x => G.degree x=9).card=5 := by rw [← ok.high,asize]
    have d := (FiveHigh86.pair_budget G sat order mass cap count bad a aDeg b bDeg ne.symm).2.2.2
    rw [ok.twinsC a ac,ok.twinsD b bd] at d; exact d
  obtain ⟨a,ac⟩ := card_pos.mp (show 0<B.C.card by rw [ok.sizeC]; decide)
  obtain ⟨b,bd⟩ := card_pos.mp (show 0<B.D.card by rw [ok.sizeD]; omega)
  have budget (root : V) (high : G.degree root=9) (U : Finset V) (sub : U⊆(G.neighborFinset root)ᶜ)
      (ia : Independent G U) (degrees : ∀ z∈U, G.degree z=9) (same : ∀ z∈U, (mask G (G.neighborFinset root) z).card=m) :
      U.card*9+D (G.neighborFinset root)ᶜ≤3+2+2*(U.card*m) := by
    have count : (univ.filter fun x => G.degree x=9).card=5 := by rw [← ok.high,asize]
    have h := (FiveHigh86.root_budget G sat order mass cap count bad root high).2 U sub ia
    change (∑ z∈U,G.degree z)+D (G.neighborFinset root)ᶜ≤5+2*(∑ z∈U,(mask G (G.neighborFinset root) z).card) at h
    rw [sum_congr rfl degrees,sum_congr rfl same,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h
    exact h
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
  have empty (root : V) (dr : G.degree root=9) : D (G.neighborFinset root)ᶜ≤5 := by
    have count : (univ.filter fun x => G.degree x=9).card=5 := by rw [← ok.high,asize]
    have h := (FiveHigh86.root_budget G sat order mass cap count bad root dr).2 ∅
      (empty_subset _) (fun x hx => (notMem_empty _ hx).elim)
    simpa only [D,deficit,sum_empty,zero_add,mul_zero,add_zero] using h
  have ds := empty a (high a (mem_union_left _ ac))
  have dr := empty b (high b (mem_union_right _ bd))
  rw [ok.twinsC a ac] at ds; rw [ok.twinsD b bd] at dr
  have miss := (FiveHighParts.missing_cross G B) sat.prop
  have anti (x y) (xy : G.Adj x y) (T : Finset V) : n T x+n T y≤T.card := by
    have h := card_le_card (show mask G T x∪mask G T y⊆T from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop T xy)] at h
  refine ⟨by omega,by omega,kc,total,by simpa only [Nat.mul_comm (5-2)] using fsum,
    by simpa only [Nat.mul_comm 5] using psum,by simpa only [Nat.mul_comm (8-2)] using qsum,kk,?_,?_,?_,?_,fun x => (miss x).1,?_⟩
  · change 2*e+16*m =98+(∑ x∈B.K, n B.K x)+2*D B.K
    omega
  · change D B.P+D B.K+3*(9-2*m)≤5; omega
  · change D B.Q+D B.K+2*(9-2*m)≤5; omega
  · have h := dense a b ac bd; change 4*B.P.card≤e+2; omega
  · intro x y xy; exact ⟨anti x y xy B.F,anti x y xy B.P,anti x y xy B.Q,(miss x).2 y xy⟩

/-- Neighbor counts in the common block and the two differences, followed by
the deficit from degree eight, for one residual vertex. -/
private structure Row where
  f : ℕ
  p : ℕ
  q : ℕ
  d : ℕ

private def bit (a : Bool) : ℕ := if a then 1 else 0

/-- The degree equation determines the common-neighborhood count from the other counts. -/
private def rows (e degree : ℕ) : List Row := do
  let p ← List.range 6
  let q ← List.range 6
  let d ← List.range 3
  let used := p+q+d+degree
  if used≤8 ∧ 8-used≤4 ∧ e+p*q≤25 then
    return ⟨8-used,p,q,d⟩
  else
    failure

/-- Adjacent rows have disjoint neighbor sets in each block and exclude
disjoint rectangles of edges between the two differences. -/
private abbrev pairOK (edge : Bool) (e : ℕ) (a b : Row) : Prop :=
  edge=true → a.f+b.f≤4 ∧ a.p+b.p≤5 ∧ a.q+b.q≤5 ∧ e+a.p*a.q+b.p*b.q≤25

/-- The two difference blocks have remaining degree budgets 25 and 30. -/
private abbrev regionOK (e d : ℕ) (a b c : Row) : Prop :=
  let sumP := e+a.p+b.p+c.p
  let sumQ := e+a.q+b.q+c.q
  sumP≤25 ∧ sumQ≤30 ∧ 25-sumP+d≤2 ∧ 30-sumQ+d≤3 ∧ a.d+b.d+c.d=d ∧ 18≤e ∧ a.f+b.f+c.f≤12

private def charge (r : Row) (color : Bool) : ℕ := if color then r.q else r.f+r.p

private def edgeCharge (edge i j : Bool) : ℕ := if edge && (i==j) then 1 else 0

/-- Fix P, F and the pair to false, and Q and the triple to true. The
pair contributes eight edges into F. The remaining losses touch the residual triple. -/
private def cost (ab ac bc : Bool) (a b c : Row) (i j k : Bool) : ℕ :=
  8+charge a i+charge b j+charge c k+edgeCharge ab i j+edgeCharge ac i k+edgeCharge bc j k

private def colors := [false,true]

private def good (ab ac bc : Bool) (a b c : Row) : Bool :=
  colors.any fun i => colors.any fun j => colors.any fun k => decide (cost ab ac bc a b c i j k≤17)

private def checkTail (ab ac bc : Bool) (e d : ℕ) (bs cs : List Row) (a : Row) : Bool :=
  bs.all fun b =>
    if pairOK ab e a b ∧ a.d+b.d≤d ∧ e+a.p+b.p≤25 ∧ e+a.q+b.q≤30 ∧
        23+d≤e+a.p+b.p+5 ∧ 27+d≤e+a.q+b.q+5 then
      cs.all fun c => !(decide (regionOK e d a b c ∧ pairOK ac e a c ∧ pairOK bc e b c)) || good ab ac bc a b c
    else true

private def checkGraph (ab ac bc : Bool) (d : ℕ) : Bool :=
  let e := 17+bit ab+bit ac+bit bc+d
  if e<18 then true else
    (rows e (bit ab+bit ac)).all (checkTail ab ac bc e d (rows e (bit ab+bit bc)) (rows e (bit ac+bit bc)))

private def table18_0 : List Row := [
  ⟨4,0,2,2⟩, ⟨4,0,3,1⟩, ⟨3,0,3,2⟩, ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨2,0,4,2⟩,
  ⟨3,0,5,0⟩, ⟨2,0,5,1⟩, ⟨1,0,5,2⟩, ⟨4,1,1,2⟩, ⟨4,1,2,1⟩, ⟨3,1,2,2⟩,
  ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨2,1,3,2⟩, ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨1,1,4,2⟩,
  ⟨2,1,5,0⟩, ⟨1,1,5,1⟩, ⟨0,1,5,2⟩, ⟨4,2,0,2⟩, ⟨4,2,1,1⟩, ⟨3,2,1,2⟩,
  ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨2,2,2,2⟩, ⟨3,2,3,0⟩, ⟨2,2,3,1⟩, ⟨1,2,3,2⟩,
  ⟨4,3,0,1⟩, ⟨3,3,0,2⟩, ⟨4,3,1,0⟩, ⟨3,3,1,1⟩, ⟨2,3,1,2⟩, ⟨3,3,2,0⟩,
  ⟨2,3,2,1⟩, ⟨1,3,2,2⟩, ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨2,4,0,2⟩, ⟨3,4,1,0⟩,
  ⟨2,4,1,1⟩, ⟨1,4,1,2⟩, ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨1,5,0,2⟩, ⟨2,5,1,0⟩,
  ⟨1,5,1,1⟩, ⟨0,5,1,2⟩]
private theorem rows18_0 : rows 18 0=table18_0 := by rfl

private def table18_1 : List Row := [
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
private theorem rows18_1 : rows 18 1=table18_1 := by rfl

private def table19_0 : List Row := [
  ⟨4,0,2,2⟩, ⟨4,0,3,1⟩, ⟨3,0,3,2⟩, ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨2,0,4,2⟩,
  ⟨3,0,5,0⟩, ⟨2,0,5,1⟩, ⟨1,0,5,2⟩, ⟨4,1,1,2⟩, ⟨4,1,2,1⟩, ⟨3,1,2,2⟩,
  ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨2,1,3,2⟩, ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨1,1,4,2⟩,
  ⟨2,1,5,0⟩, ⟨1,1,5,1⟩, ⟨0,1,5,2⟩, ⟨4,2,0,2⟩, ⟨4,2,1,1⟩, ⟨3,2,1,2⟩,
  ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨2,2,2,2⟩, ⟨3,2,3,0⟩, ⟨2,2,3,1⟩, ⟨1,2,3,2⟩,
  ⟨4,3,0,1⟩, ⟨3,3,0,2⟩, ⟨4,3,1,0⟩, ⟨3,3,1,1⟩, ⟨2,3,1,2⟩, ⟨3,3,2,0⟩,
  ⟨2,3,2,1⟩, ⟨1,3,2,2⟩, ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨2,4,0,2⟩, ⟨3,4,1,0⟩,
  ⟨2,4,1,1⟩, ⟨1,4,1,2⟩, ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨1,5,0,2⟩, ⟨2,5,1,0⟩,
  ⟨1,5,1,1⟩, ⟨0,5,1,2⟩]
private theorem rows19_0 : rows 19 0=table19_0 := by rfl

private def table19_1 : List Row := [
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
private theorem rows19_1 : rows 19 1=table19_1 := by rfl

private def table19_2 : List Row := [
  ⟨4,0,0,2⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩,
  ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨1,0,5,0⟩, ⟨0,0,5,1⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨4,1,1,0⟩, ⟨3,1,1,1⟩,
  ⟨2,1,1,2⟩, ⟨3,1,2,0⟩, ⟨2,1,2,1⟩, ⟨1,1,2,2⟩, ⟨2,1,3,0⟩, ⟨1,1,3,1⟩,
  ⟨0,1,3,2⟩, ⟨1,1,4,0⟩, ⟨0,1,4,1⟩, ⟨0,1,5,0⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩,
  ⟨2,2,0,2⟩, ⟨3,2,1,0⟩, ⟨2,2,1,1⟩, ⟨1,2,1,2⟩, ⟨2,2,2,0⟩, ⟨1,2,2,1⟩,
  ⟨0,2,2,2⟩, ⟨1,2,3,0⟩, ⟨0,2,3,1⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩,
  ⟨2,3,1,0⟩, ⟨1,3,1,1⟩, ⟨0,3,1,2⟩, ⟨1,3,2,0⟩, ⟨0,3,2,1⟩, ⟨2,4,0,0⟩,
  ⟨1,4,0,1⟩, ⟨0,4,0,2⟩, ⟨1,4,1,0⟩, ⟨0,4,1,1⟩, ⟨1,5,0,0⟩, ⟨0,5,0,1⟩,
  ⟨0,5,1,0⟩]
private theorem rows19_2 : rows 19 2=table19_2 := by rfl

private def table20_0 : List Row := [
  ⟨4,0,2,2⟩, ⟨4,0,3,1⟩, ⟨3,0,3,2⟩, ⟨4,0,4,0⟩, ⟨3,0,4,1⟩, ⟨2,0,4,2⟩,
  ⟨3,0,5,0⟩, ⟨2,0,5,1⟩, ⟨1,0,5,2⟩, ⟨4,1,1,2⟩, ⟨4,1,2,1⟩, ⟨3,1,2,2⟩,
  ⟨4,1,3,0⟩, ⟨3,1,3,1⟩, ⟨2,1,3,2⟩, ⟨3,1,4,0⟩, ⟨2,1,4,1⟩, ⟨1,1,4,2⟩,
  ⟨2,1,5,0⟩, ⟨1,1,5,1⟩, ⟨0,1,5,2⟩, ⟨4,2,0,2⟩, ⟨4,2,1,1⟩, ⟨3,2,1,2⟩,
  ⟨4,2,2,0⟩, ⟨3,2,2,1⟩, ⟨2,2,2,2⟩, ⟨4,3,0,1⟩, ⟨3,3,0,2⟩, ⟨4,3,1,0⟩,
  ⟨3,3,1,1⟩, ⟨2,3,1,2⟩, ⟨4,4,0,0⟩, ⟨3,4,0,1⟩, ⟨2,4,0,2⟩, ⟨3,4,1,0⟩,
  ⟨2,4,1,1⟩, ⟨1,4,1,2⟩, ⟨3,5,0,0⟩, ⟨2,5,0,1⟩, ⟨1,5,0,2⟩, ⟨2,5,1,0⟩,
  ⟨1,5,1,1⟩, ⟨0,5,1,2⟩]
private theorem rows20_0 : rows 20 0=table20_0 := by rfl

private def table20_1 : List Row := [
  ⟨4,0,1,2⟩, ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩,
  ⟨3,0,4,0⟩, ⟨2,0,4,1⟩, ⟨1,0,4,2⟩, ⟨2,0,5,0⟩, ⟨1,0,5,1⟩, ⟨0,0,5,2⟩,
  ⟨4,1,0,2⟩, ⟨4,1,1,1⟩, ⟨3,1,1,2⟩, ⟨4,1,2,0⟩, ⟨3,1,2,1⟩, ⟨2,1,2,2⟩,
  ⟨3,1,3,0⟩, ⟨2,1,3,1⟩, ⟨1,1,3,2⟩, ⟨2,1,4,0⟩, ⟨1,1,4,1⟩, ⟨0,1,4,2⟩,
  ⟨1,1,5,0⟩, ⟨0,1,5,1⟩, ⟨4,2,0,1⟩, ⟨3,2,0,2⟩, ⟨4,2,1,0⟩, ⟨3,2,1,1⟩,
  ⟨2,2,1,2⟩, ⟨3,2,2,0⟩, ⟨2,2,2,1⟩, ⟨1,2,2,2⟩, ⟨4,3,0,0⟩, ⟨3,3,0,1⟩,
  ⟨2,3,0,2⟩, ⟨3,3,1,0⟩, ⟨2,3,1,1⟩, ⟨1,3,1,2⟩, ⟨3,4,0,0⟩, ⟨2,4,0,1⟩,
  ⟨1,4,0,2⟩, ⟨2,4,1,0⟩, ⟨1,4,1,1⟩, ⟨0,4,1,2⟩, ⟨2,5,0,0⟩, ⟨1,5,0,1⟩,
  ⟨0,5,0,2⟩, ⟨1,5,1,0⟩, ⟨0,5,1,1⟩]
private theorem rows20_1 : rows 20 1=table20_1 := by rfl

private def table20_2 : List Row := [
  ⟨4,0,0,2⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩,
  ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨1,0,5,0⟩, ⟨0,0,5,1⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨4,1,1,0⟩, ⟨3,1,1,1⟩,
  ⟨2,1,1,2⟩, ⟨3,1,2,0⟩, ⟨2,1,2,1⟩, ⟨1,1,2,2⟩, ⟨2,1,3,0⟩, ⟨1,1,3,1⟩,
  ⟨0,1,3,2⟩, ⟨1,1,4,0⟩, ⟨0,1,4,1⟩, ⟨0,1,5,0⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩,
  ⟨2,2,0,2⟩, ⟨3,2,1,0⟩, ⟨2,2,1,1⟩, ⟨1,2,1,2⟩, ⟨2,2,2,0⟩, ⟨1,2,2,1⟩,
  ⟨0,2,2,2⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨2,3,1,0⟩, ⟨1,3,1,1⟩,
  ⟨0,3,1,2⟩, ⟨2,4,0,0⟩, ⟨1,4,0,1⟩, ⟨0,4,0,2⟩, ⟨1,4,1,0⟩, ⟨0,4,1,1⟩,
  ⟨1,5,0,0⟩, ⟨0,5,0,1⟩, ⟨0,5,1,0⟩]
private theorem rows20_2 : rows 20 2=table20_2 := by rfl

private def table21_1 : List Row := [
  ⟨4,0,1,2⟩, ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩,
  ⟨3,0,4,0⟩, ⟨2,0,4,1⟩, ⟨1,0,4,2⟩, ⟨2,0,5,0⟩, ⟨1,0,5,1⟩, ⟨0,0,5,2⟩,
  ⟨4,1,0,2⟩, ⟨4,1,1,1⟩, ⟨3,1,1,2⟩, ⟨4,1,2,0⟩, ⟨3,1,2,1⟩, ⟨2,1,2,2⟩,
  ⟨3,1,3,0⟩, ⟨2,1,3,1⟩, ⟨1,1,3,2⟩, ⟨2,1,4,0⟩, ⟨1,1,4,1⟩, ⟨0,1,4,2⟩,
  ⟨4,2,0,1⟩, ⟨3,2,0,2⟩, ⟨4,2,1,0⟩, ⟨3,2,1,1⟩, ⟨2,2,1,2⟩, ⟨3,2,2,0⟩,
  ⟨2,2,2,1⟩, ⟨1,2,2,2⟩, ⟨4,3,0,0⟩, ⟨3,3,0,1⟩, ⟨2,3,0,2⟩, ⟨3,3,1,0⟩,
  ⟨2,3,1,1⟩, ⟨1,3,1,2⟩, ⟨3,4,0,0⟩, ⟨2,4,0,1⟩, ⟨1,4,0,2⟩, ⟨2,4,1,0⟩,
  ⟨1,4,1,1⟩, ⟨0,4,1,2⟩, ⟨2,5,0,0⟩, ⟨1,5,0,1⟩, ⟨0,5,0,2⟩]
private theorem rows21_1 : rows 21 1=table21_1 := by rfl

private def table21_2 : List Row := [
  ⟨4,0,0,2⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩,
  ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨1,0,5,0⟩, ⟨0,0,5,1⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨4,1,1,0⟩, ⟨3,1,1,1⟩,
  ⟨2,1,1,2⟩, ⟨3,1,2,0⟩, ⟨2,1,2,1⟩, ⟨1,1,2,2⟩, ⟨2,1,3,0⟩, ⟨1,1,3,1⟩,
  ⟨0,1,3,2⟩, ⟨1,1,4,0⟩, ⟨0,1,4,1⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨2,2,0,2⟩,
  ⟨3,2,1,0⟩, ⟨2,2,1,1⟩, ⟨1,2,1,2⟩, ⟨2,2,2,0⟩, ⟨1,2,2,1⟩, ⟨0,2,2,2⟩,
  ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨2,3,1,0⟩, ⟨1,3,1,1⟩, ⟨0,3,1,2⟩,
  ⟨2,4,0,0⟩, ⟨1,4,0,1⟩, ⟨0,4,0,2⟩, ⟨1,4,1,0⟩, ⟨0,4,1,1⟩, ⟨1,5,0,0⟩,
  ⟨0,5,0,1⟩]
private theorem rows21_2 : rows 21 2=table21_2 := by rfl

private def table22_2 : List Row := [
  ⟨4,0,0,2⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩,
  ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨1,0,5,0⟩, ⟨0,0,5,1⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨4,1,1,0⟩, ⟨3,1,1,1⟩,
  ⟨2,1,1,2⟩, ⟨3,1,2,0⟩, ⟨2,1,2,1⟩, ⟨1,1,2,2⟩, ⟨2,1,3,0⟩, ⟨1,1,3,1⟩,
  ⟨0,1,3,2⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨2,2,0,2⟩, ⟨3,2,1,0⟩, ⟨2,2,1,1⟩,
  ⟨1,2,1,2⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨2,3,1,0⟩, ⟨1,3,1,1⟩,
  ⟨0,3,1,2⟩, ⟨2,4,0,0⟩, ⟨1,4,0,1⟩, ⟨0,4,0,2⟩, ⟨1,5,0,0⟩, ⟨0,5,0,1⟩]
private theorem rows22_2 : rows 22 2=table22_2 := by rfl

private theorem all_cons_of {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x=true) (ht : xs.all f=true) : (x::xs).all f=true := by simp [hx,ht]

private theorem cert00 : checkGraph false false false 0=true := by
  decide
private theorem cert01 : checkGraph false false true 0=true := by
  change (rows 18 0).all (checkTail false false true 18 0 (rows 18 1) (rows 18 1))=true
  simp only [rows18_0, rows18_1]
  unfold table18_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert02 : checkGraph false true false 0=true := by
  change (rows 18 1).all (checkTail false true false 18 0 (rows 18 0) (rows 18 1))=true
  simp only [rows18_0, rows18_1]
  unfold table18_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert03 : checkGraph false true true 0=true := by
  change (rows 19 1).all (checkTail false true true 19 0 (rows 19 1) (rows 19 2))=true
  simp only [rows19_1, rows19_2]
  unfold table19_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert04 : checkGraph true false false 0=true := by
  change (rows 18 1).all (checkTail true false false 18 0 (rows 18 1) (rows 18 0))=true
  simp only [rows18_0, rows18_1]
  unfold table18_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert05 : checkGraph true false true 0=true := by
  change (rows 19 1).all (checkTail true false true 19 0 (rows 19 2) (rows 19 1))=true
  simp only [rows19_1, rows19_2]
  unfold table19_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert06 : checkGraph true true false 0=true := by
  change (rows 19 2).all (checkTail true true false 19 0 (rows 19 1) (rows 19 1))=true
  simp only [rows19_1, rows19_2]
  unfold table19_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert07 : checkGraph true true true 0=true := by
  change (rows 20 2).all (checkTail true true true 20 0 (rows 20 2) (rows 20 2))=true
  simp only [rows20_2]
  unfold table20_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert10 : checkGraph false false false 1=true := by
  change (rows 18 0).all (checkTail false false false 18 1 (rows 18 0) (rows 18 0))=true
  simp only [rows18_0]
  unfold table18_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert11 : checkGraph false false true 1=true := by
  change (rows 19 0).all (checkTail false false true 19 1 (rows 19 1) (rows 19 1))=true
  simp only [rows19_0, rows19_1]
  unfold table19_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert12 : checkGraph false true false 1=true := by
  change (rows 19 1).all (checkTail false true false 19 1 (rows 19 0) (rows 19 1))=true
  simp only [rows19_0, rows19_1]
  unfold table19_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert13 : checkGraph false true true 1=true := by
  change (rows 20 1).all (checkTail false true true 20 1 (rows 20 1) (rows 20 2))=true
  simp only [rows20_1, rows20_2]
  unfold table20_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert14 : checkGraph true false false 1=true := by
  change (rows 19 1).all (checkTail true false false 19 1 (rows 19 1) (rows 19 0))=true
  simp only [rows19_0, rows19_1]
  unfold table19_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert15 : checkGraph true false true 1=true := by
  change (rows 20 1).all (checkTail true false true 20 1 (rows 20 2) (rows 20 1))=true
  simp only [rows20_1, rows20_2]
  unfold table20_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert16 : checkGraph true true false 1=true := by
  change (rows 20 2).all (checkTail true true false 20 1 (rows 20 1) (rows 20 1))=true
  simp only [rows20_1, rows20_2]
  unfold table20_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert17 : checkGraph true true true 1=true := by
  change (rows 21 2).all (checkTail true true true 21 1 (rows 21 2) (rows 21 2))=true
  simp only [rows21_2]
  unfold table21_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert20 : checkGraph false false false 2=true := by
  change (rows 19 0).all (checkTail false false false 19 2 (rows 19 0) (rows 19 0))=true
  simp only [rows19_0]
  unfold table19_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert21 : checkGraph false false true 2=true := by
  change (rows 20 0).all (checkTail false false true 20 2 (rows 20 1) (rows 20 1))=true
  simp only [rows20_0, rows20_1]
  unfold table20_0
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert22 : checkGraph false true false 2=true := by
  change (rows 20 1).all (checkTail false true false 20 2 (rows 20 0) (rows 20 1))=true
  simp only [rows20_0, rows20_1]
  unfold table20_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert23 : checkGraph false true true 2=true := by
  change (rows 21 1).all (checkTail false true true 21 2 (rows 21 1) (rows 21 2))=true
  simp only [rows21_1, rows21_2]
  unfold table21_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert24 : checkGraph true false false 2=true := by
  change (rows 20 1).all (checkTail true false false 20 2 (rows 20 1) (rows 20 0))=true
  simp only [rows20_0, rows20_1]
  unfold table20_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert25 : checkGraph true false true 2=true := by
  change (rows 21 1).all (checkTail true false true 21 2 (rows 21 2) (rows 21 1))=true
  simp only [rows21_1, rows21_2]
  unfold table21_1
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert26 : checkGraph true true false 2=true := by
  change (rows 21 2).all (checkTail true true false 21 2 (rows 21 1) (rows 21 1))=true
  simp only [rows21_1, rows21_2]
  unfold table21_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem cert27 : checkGraph true true true 2=true := by
  change (rows 22 2).all (checkTail true true true 22 2 (rows 22 2) (rows 22 2))=true
  simp only [rows22_2]
  unfold table22_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl
private theorem checked (ab ac bc : Bool) (d : ℕ) (hd : d≤2) : checkGraph ab ac bc d=true := by
  interval_cases d <;> cases ab <;> cases ac <;> cases bc
  · exact cert00
  · exact cert01
  · exact cert02
  · exact cert03
  · exact cert04
  · exact cert05
  · exact cert06
  · exact cert07
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27

private theorem mem_rows {e degree : ℕ} (r : Row) (p : r.p≤5) (q : r.q≤5) (d : r.d≤2)
    (f : r.f≤4) (eq : r.f+r.p+r.q+r.d+degree=8) (rectangle : e+r.p*r.q≤25) :
    r∈rows e degree := by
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

private theorem find_cut (ab ac bc : Bool) (d e : ℕ) (a b c : Row) (hd : d≤2)
    (edges : e=17+bit ab+bit ac+bit bc+d)
    (cp : c.p≤5) (cq : c.q≤5) (ra : a∈rows e (bit ab+bit ac)) (rb : b∈rows e (bit ab+bit bc))
    (rc : c∈rows e (bit ac+bit bc)) (region : regionOK e d a b c)
    (hab : pairOK ab e a b) (hac : pairOK ac e a c) (hbc : pairOK bc e b c) :
    ∃ i j k, cost ab ac bc a b c i j k≤17 := by
  have h := checked ab ac bc d hd
  unfold checkGraph at h
  dsimp only at h
  rw [← edges] at h
  have reg := region
  dsimp only [regionOK] at reg
  rw [if_neg (by omega : ¬e<18)] at h
  have ha := List.all_eq_true.mp h a ra
  unfold checkTail at ha
  have hb := List.all_eq_true.mp ha b rb
  rw [if_pos ⟨hab,by omega,by omega,by omega,by omega,by omega⟩] at hb
  have hc := List.all_eq_true.mp hb c rc
  have gd : good ab ac bc a b c=true := by
    simpa only [decide_eq_true (show regionOK e d a b c ∧ pairOK ac e a c ∧ pairOK bc e b c from ⟨region,hac,hbc⟩),
      Bool.not_true,Bool.false_or] using hc
  unfold good at gd
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp gd
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hj
  exact ⟨i,j,k,of_decide_eq_true hk⟩



private noncomputable def linked (x y : V) : Bool := decide (G.Adj x y)
private noncomputable def graphRow (x : V) : Row :=
  ⟨FiveHighParts.attachments G B.F x, FiveHighParts.attachments G B.P x,
   FiveHighParts.attachments G B.Q x, 8-G.degree x⟩

omit [Fintype V] in
private theorem link_symm (x y : V) : linked G y x=linked G x y := by
  simp only [linked,G.adj_comm y x]

private theorem rowDegree (T : Finset V) (x : V) :
    FiveHighParts.attachments G T x=∑ y∈T, bit (linked G x y) := by
  classical
  have filt : T.filter (G.Adj x)=G.neighborFinset x∩T := by ext; simp [and_comm]
  simp [bit,linked,FiveHighParts.attachments,filt]

/-- A four-vertex overlap leaves three residual vertices. Giving them their
individual colors and using fixed colors on the five other blocks turns
the checked cost into the exact monochromatic-edge count on the graph. -/
private theorem lift (ok : B.Valid G) (m : B.F.card=4) (x y z : V)
    (sum3 : ∀ h : V → ℕ, (∑ t∈B.K, h t)=h x+h y+h z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (i j k : Bool) :
    ∃ c : V → Bool, lossOn G univ c=2*cost (linked G x y) (linked G x z) (linked G y z)
      (graphRow G B x) (graphRow G B y) (graphRow G B z) i j k := by
  classical
  let paint (w : V) := if w=x then i else if w=y then j else k
  have px : paint x=i := by simp [paint]
  have py : paint y=j := by simp [paint,xy.symm]
  have pz : paint z=k := by simp [paint,xz.symm,yz.symm]
  let edge (s t : V) : ℕ := if G.Adj s t ∧ paint s=paint t then 1 else 0
  have diag (s) : edge s s=0 := by simp [edge]
  have rev (s t) : edge t s=edge s t := by simp only [edge,G.adj_comm t s,show (paint t=paint s) ↔ (paint s=paint t) from eq_comm]
  have asEdge (s t) : edge s t=edgeCharge (linked G s t) (paint s) (paint t) := by simp [edge,edgeCharge,linked]
  have internal : lossOn G B.K paint = 2*(edgeCharge (linked G x y) i j +
      edgeCharge (linked G x z) i k+edgeCharge (linked G y z) j k) := by
    change (∑ s∈B.K, ∑ t∈B.K, edge s t)=_
    simp only [sum3]
    rw [diag x,diag y,diag z,rev x y,rev x z,rev y z]
    simp only [asEdge,px,py,pz]
    omega
  obtain ⟨color,h⟩ := B.realize G ok false true true false paint
  refine ⟨color,h.trans ?_⟩
  have term (w : V) :
      (if paint w=false then 1 else 0)*(G.neighborFinset w∩B.F).card+
      (if paint w=false then 1 else 0)*(G.neighborFinset w∩B.P).card+
      (if paint w=true then 1 else 0)*(G.neighborFinset w∩B.Q).card=charge (graphRow G B w) (paint w) := by
    cases paint w <;> simp [charge,graphRow,FiveHighParts.attachments]
  simp only [FiveHighParts.score,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
    zero_mul,one_mul,zero_add,add_zero,m,internal,term,sum3,px,py,pz,cost]
  omega

/-- In the five-high triple/pair configuration on 22 vertices with 86
edges, overlap four always admits a cut losing at most seventeen edges. -/
theorem four_overlap_cut (ok : B.Valid G) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9) (m : B.F.card=4) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  by_contra bad
  have adm := profile G B ok sat order mass cap bad
  have ps : B.P.card=5 := by have := adm.side; omega
  have qs : B.Q.card=5 := adm.otherSide.trans ps
  have size : B.K.card=3 := by have := adm.remainder; omega
  obtain ⟨x,y,z,xy,xz,yz,parts⟩ := Finset.card_eq_three.mp size
  have sum3 (h : V → ℕ) : (∑ t∈B.K, h t)=h x+h y+h z := by
    rw [parts]; simp [xy,xz,yz,Nat.add_assoc]
  have hx : x∈B.K := parts ▸ by simp
  have hy : y∈B.K := parts ▸ by simp
  have hz : z∈B.K := parts ▸ by simp
  let r := graphRow G B
  let e := B.crossEdges G
  let d := FiveHighParts.deficit G B.K
  let ab := linked G x y
  let ac := linked G x z
  let bc := linked G y z
  have diag (t) : bit (linked G t t)=0 := by simp [bit,linked]
  have ax : FiveHighParts.attachments G B.K x=bit ab+bit ac := by
    rw [rowDegree,sum3,diag,zero_add]
  have ay : FiveHighParts.attachments G B.K y=bit ab+bit bc := by
    rw [rowDegree,sum3,diag,add_zero,link_symm G x y]
  have az : FiveHighParts.attachments G B.K z=bit ac+bit bc := by
    rw [rowDegree,sum3,diag,add_zero,link_symm G x z,link_symm G y z]
  have dsum : (r x).d+(r y).d+(r z).d=d :=
    (sum3 (fun t => 8-G.degree t)).symm
  have left := adm.leftBudget; have right := adm.rightBudget
  rw [m] at left right
  change FiveHighParts.deficit G B.P+d+3≤5 at left
  change FiveHighParts.deficit G B.Q+d+2≤5 at right
  have hd : d≤2 := by omega
  have edges := adm.edgeBalance
  rw [m,sum3,ax,ay,az] at edges
  change 2*e+16*4=98+(bit ab+bit ac+(bit ab+bit bc)+(bit ac+bit bc))+2*d at edges
  have ee : e=17+bit ab+bit ac+bit bc+d := by omega
  have ins (t : V) (mem : t∈B.K) (dt : (r t).d≤2) : r t∈rows e (FiveHighParts.attachments G B.K t) := by
    have bound (T : Finset V) : FiveHighParts.attachments G T t≤T.card := card_le_card inter_subset_right
    have p : (r t).p≤5 := (bound B.P).trans_eq ps
    have q : (r t).q≤5 := (bound B.Q).trans_eq qs
    have f : (r t).f≤4 := (bound B.F).trans_eq m
    have localDeg := adm.localDegree t mem
    change (r t).d+(r t).f+(r t).p+(r t).q+FiveHighParts.attachments G B.K t=8 at localDeg
    have rect := adm.missing t; rw [ps,qs] at rect
    exact mem_rows _ p q dt f (by omega) rect
  have ra := ins x hx (by omega)
  have rb := ins y hy (by omega)
  have rc := ins z hz (by omega)
  rw [ax] at ra; rw [ay] at rb; rw [az] at rc
  have pair (s t : V) : pairOK (linked G s t) e (r s) (r t) := by
    intro edge
    have hit : G.Adj s t := of_decide_eq_true edge
    have h := adm.alongEdge s t hit
    rw [m,ps,qs] at h; exact h
  have regional : regionOK e d (r x) (r y) (r z) := by
    have p := adm.leftDegree; have q := adm.rightDegree
    rw [sum3,ps] at p; rw [sum3,qs] at q
    change FiveHighParts.deficit G B.P+e+((r x).p+(r y).p+(r z).p)=5*5 at p
    change FiveHighParts.deficit G B.Q+e+((r x).q+(r y).q+(r z).q)=6*5 at q
    have de := adm.dense
    rw [ps] at de
    change 4*5≤e+2 at de
    have sf := adm.commonDegree
    rw [sum3,m] at sf
    change deficit G B.F+((r x).f+(r y).f+(r z).f)=3*4 at sf
    dsimp only [regionOK]; exact ⟨by omega,by omega,by omega,by omega,dsum,by omega,by omega⟩
  obtain ⟨i,j,k,small⟩ := find_cut ab ac bc d e (r x) (r y) (r z) hd ee ((card_le_card inter_subset_right).trans_eq ps) ((card_le_card inter_subset_right).trans_eq qs) ra rb rc regional (pair x y) (pair x z) (pair y z)
  obtain ⟨color,h⟩ := lift G B ok m x y z sum3 xy xz yz i j k
  change lossOn G univ color=2*cost ab ac bc (r x) (r y) (r z) i j k at h
  exact bad ⟨color,by omega⟩

private theorem internal_upper (T : Finset V) (color : V → Bool) :
    lossOn G T color≤2*(G.induce (T : Set V)).edgeFinset.card := by
  classical
  rw [← FiveHighParts.induced_volume]
  apply sum_le_sum; intro x _
  rw [rowDegree]
  change (∑ y∈T, if G.Adj x y ∧ color x=color y then 1 else 0)≤_
  apply sum_le_sum; intro y _; by_cases h : G.Adj x y <;> by_cases same : color x=color y <;> simp [bit,linked,h,same]

/-- For either color of the common block, minimize the cost at each
residual vertex independently, charging every internal edge as a loss. -/
private theorem greedy (ok : B.Valid G) (m : B.F.card=5) (p4 : B.P.card=4) (q4 : B.Q.card=4)
    (side : Bool) :
    ∃ color : V → Bool, lossOn G univ color≤2*(G.induce (B.K : Set V)).edgeFinset.card+
      2*((if side then 12 else 8)+∑ t∈B.K,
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
  obtain ⟨color,e⟩ := B.realize G ok side true (!side) (!side) k
  have fixed : (3*((if (!side)=side then 1 else 0)*B.F.card+(if (!side)=false then 1 else 0)*B.P.card)+
      2*((if (!side)=side then 1 else 0)*B.F.card+(if (!side)=true then 1 else 0)*B.Q.card))=
      (if side then 12 else 8) := by cases side <;> simp [m,p4,q4]
  have eq : B.score G side true (!side) (!side) k=lossOn G B.K k+
      2*((if side then 12 else 8)+∑ t∈B.K, min (l t) (r t)) := by
    simp only [FiveHighParts.score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,fixed]
  refine ⟨color,?_⟩
  rw [e,eq]; exact Nat.add_le_add_right (internal_upper G B.K k) _

private theorem residual_budget (ok : B.Valid G) (adm : Profile G B) (m : B.F.card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    9≤2*(G.induce (B.K : Set V)).edgeFinset.card+deficit G B.K := by
  classical
  let g := (G.induce (B.K : Set V)).edgeFinset.card
  let d := FiveHighParts.deficit G
  let e := B.crossEdges G
  by_contra! small
  change 2*g+d B.K<9 at small
  have vol := FiveHighParts.induced_volume G B.K
  have row (x : V) : (∑ y∈B.K, mono G (fun _ => true) x y)=attachments G B.K x := by
    simpa only [if_true,one_mul,mask,attachments] using FiveHighParts.constant_row G (fun _ => true) B.K true (fun _ _ => rfl) x
  have cost : B.score G false false true true (fun _ => true) =
      (∑ z∈B.K, attachments G B.K z)+2*B.crossEdges G := by
    simp [score,lossOn,row,crossEdges,attachments]
  have h := adm.edgeBalance
  rw [m] at h
  obtain ⟨color,real⟩ := B.realize G ok false false true true (fun _ => true)
  rw [cost] at real
  change (∑ x∈B.K, attachments G B.K x)=2*g at vol
  change 2*e+16*5=98+(∑ x∈B.K, attachments G B.K x)+2*d B.K at h
  change lossOn G univ color=(∑ x∈B.K,attachments G B.K x)+2*e at real
  exact bad ⟨color,by omega⟩

/-- In the five-overlap triple/pair configuration, at most two edges
among the four residual vertices suffice for a seventeen-edge cut. -/
theorem five_sparse_cut (ok : B.Valid G) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9) (m : B.F.card=5)
    (two : (G.induce (B.K : Set V)).edgeFinset.card≤2) : ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  have adm := profile G B ok sat order mass cap bad
  let g := (G.induce (B.K : Set V)).edgeFinset.card
  let d := FiveHighParts.deficit G
  let e := B.crossEdges G
  let f := FiveHighParts.attachments G B.F
  let p := FiveHighParts.attachments G B.P
  let q := FiveHighParts.attachments G B.Q
  have notThin : 9≤2*g+d B.K := residual_budget G B ok adm m bad
  have p4 : B.P.card=4 := by have h := adm.side; omega
  have q4 : B.Q.card=4 := adm.otherSide.trans p4
  have left := adm.leftBudget; have right := adm.rightBudget
  rw [m] at left right
  change d B.P+d B.K+0≤5 at left
  change d B.Q+d B.K+0≤5 at right
  change g≤2 at two
  have g2 : g=2 := by omega
  have dk : d B.K=5 := by omega
  have balance := adm.edgeBalance
  rw [m,FiveHighParts.induced_volume] at balance
  change 2*e+16*5=98+2*g+2*d B.K at balance
  have e16 : e=16 := by omega
  have sp := adm.leftDegree; rw [p4] at sp; change d B.P+e+(∑ x∈B.K, p x)=5*4 at sp
  have sq := adm.rightDegree; rw [q4] at sq; change d B.Q+e+(∑ x∈B.K, q x)=6*4 at sq
  have sf := adm.commonDegree; rw [m] at sf; change d B.F+(∑ x∈B.K, f x)=3*5 at sf
  have total := adm.totalDeficit; change d B.F+d B.P+d B.Q+d B.K=9 at total
  have sumP : (∑ x∈B.K, p x)=4 := by omega
  have sumQ : (∑ x∈B.K, q x)=8 := by omega
  have sumF : (∑ x∈B.K, f x)=11 := by omega
  have separate (x : V) : p x=0 ∨ q x=0 := by
    have h := adm.missing x; rw [p4,q4] at h
    change e+p x*q x≤4*4 at h
    exact Nat.mul_eq_zero.mp (by omega)
  obtain ⟨c₀,h₀⟩ := greedy G B ok m p4 q4 false
  obtain ⟨c₁,h₁⟩ := greedy G B ok m p4 q4 true
  simp only [Bool.false_eq_true,if_false,if_true,add_zero] at h₀ h₁
  change lossOn G univ c₀≤2*g+2*(8+∑ x∈B.K, min (p x+f x) (q x)) at h₀
  change lossOn G univ c₁≤2*g+2*(12+∑ x∈B.K, min (p x) (q x+f x)) at h₁
  have big (c : V → Bool) : 34<lossOn G univ c := by by_contra! h; exact bad ⟨c,h⟩
  have v₀ := big c₀; have v₁ := big c₁
  have le₀ (x : V) (_ : x∈B.K) : min (p x+f x) (q x)≤q x := min_le_right _ _
  have le₁ (x : V) (_ : x∈B.K) : min (p x) (q x+f x)≤p x := min_le_left _ _
  have s₀ := Finset.sum_le_sum le₀; have s₁ := Finset.sum_le_sum le₁
  have eq₀ := (Finset.sum_eq_sum_iff_of_le le₀).mp (by omega)
  have eq₁ := (Finset.sum_eq_sum_iff_of_le le₁).mp (by omega)
  have lower (x : V) (hx : x∈B.K) : p x+q x≤f x := by
    have a := (eq₀ x hx).symm.trans_le (min_le_left _ _)
    have b := (eq₁ x hx).symm.trans_le (min_le_right _ _)
    rcases separate x with h|h <;> omega
  have impossible := Finset.sum_le_sum lower
  rw [sum_add_distrib,sumP,sumQ,sumF] at impossible
  omega

/-- Any remaining five-high obstruction has a five-vertex common neighborhood
and three or four residual edges, with the following degree deficits. -/
theorem residual_frontier (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ T : FiveHighParts V, T.Valid G ∧ Profile G T ∧ T.F.card=5 ∧
      let g := (G.induce (T.K : Set V)).edgeFinset.card
      let d := FiveHighParts.deficit G T.K
      T.crossEdges G=9+g+d ∧ ((g=3 ∧ 3≤d ∧ d≤4) ∨ (g=4 ∧ 1≤d ∧ d≤3)) := by
  classical
  obtain ⟨T,ok,_⟩ := FourTypes86.block_obstruction G sat order mass cap five bad
  have adm := profile G T ok sat order mass cap bad
  have m : T.F.card=5 := ok.overlap.resolve_left fun four => bad (four_overlap_cut G T ok sat order mass cap four)
  have hard := residual_budget G T ok adm m bad
  refine ⟨T,ok,adm,m,?_⟩
  let H := G.induce (T.K : Set V)
  let g := H.edgeFinset.card
  let d := FiveHighParts.deficit G T.K
  let e := T.crossEdges G
  change e=9+g+d ∧ ((g=3 ∧ 3≤d ∧ d≤4) ∨ (g=4 ∧ 1≤d ∧ d≤3))
  change 9≤2*g+d at hard
  have lo : 3≤g := by by_contra! h; exact bad (five_sparse_cut G T ok sat order mass cap m (by change g≤2; omega))
  have k4 : T.K.card=4 := by have h := adm.remainder; omega
  have ord : Fintype.card (T.K : Set V)=4 := by rw [← Set.toFinset_card]; simpa using k4
  have tri : H.CliqueFree 3 := (SimpleGraph.cliqueFree_induce_iff G (T.K : Set V) 3).mpr sat.prop.cliqueFreeOn
  have hi := tri.card_edgeFinset_le (r:=2)
  dsimp only at hi; rw [ord] at hi; change g≤4 at hi
  have p4 : T.P.card=4 := by have h := adm.side; omega
  have q4 := adm.otherSide.trans p4
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0<T.K.card by omega)
  have mx := adm.missing x; rw [p4,q4] at mx; change e+_≤4*4 at mx
  have balance := adm.edgeBalance; rw [m,FiveHighParts.induced_volume] at balance
  change 2*e+16*5=98+2*g+2*d at balance
  omega

#print axioms residual_frontier
#print axioms four_overlap_cut
#print axioms five_sparse_cut

end Erdos23AdjacentNine.TwoBlocks86
