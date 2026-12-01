import AdjacentNine

open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical

namespace Erdos23FourOverlap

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
  let d ← List.range 2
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
  sumP≤25 ∧ sumQ≤30 ∧ 25-sumP+d≤1 ∧ 30-sumQ+d≤2 ∧ a.d+b.d+c.d=d

private def charge (r : Row) (color : Bool) : ℕ := if color then r.q else r.f+r.p

private def edgeCharge (edge i j : Bool) : ℕ := if edge && (i==j) then 1 else 0

/-- Fix P, F and the pair to false, and Q and the triple to true. The
pair contributes eight edges into F. The remaining losses touch the residual triple. -/
private def cost (ab ac bc : Bool) (a b c : Row) (i j k : Bool) : ℕ :=
  8+charge a i+charge b j+charge c k+edgeCharge ab i j+edgeCharge ac i k+edgeCharge bc j k

private def colors := [false,true]

private def good (ab ac bc : Bool) (a b c : Row) : Bool :=
  colors.any fun i => colors.any fun j => colors.any fun k => decide (cost ab ac bc a b c i j k≤17)

/-- In a putative obstruction the residual deficit is zero or one. For
each choice of the three labeled edges, their count plus 18 plus that
deficit is the exact number of edges between the two differences. -/
private def checkGraph (ab ac bc : Bool) (d : ℕ) : Bool :=
  let e := 18+bit ab+bit ac+bit bc+d
  (rows e (bit ab+bit ac)).all fun a =>
    (rows e (bit ab+bit bc)).all fun b =>
      if pairOK ab e a b then
        (rows e (bit ac+bit bc)).all fun c =>
          !(decide (regionOK e d a b c ∧ pairOK ac e a c ∧ pairOK bc e b c)) || good ab ac bc a b c
      else true

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checked (ab ac bc : Bool) (d : ℕ) (hd : d≤1) :
    checkGraph ab ac bc d=true := by
  interval_cases d <;> cases ab <;> cases ac <;> cases bc <;> decide +kernel

private theorem mem_rows {e degree : ℕ} (r : Row) (p : r.p≤5) (q : r.q≤5) (d : r.d≤1)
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

private theorem find_cut (ab ac bc : Bool) (d e : ℕ) (a b c : Row) (hd : d≤1)
    (edges : e=18+bit ab+bit ac+bit bc+d)
    (ra : a∈rows e (bit ab+bit ac)) (rb : b∈rows e (bit ab+bit bc))
    (rc : c∈rows e (bit ac+bit bc)) (region : regionOK e d a b c)
    (hab : pairOK ab e a b) (hac : pairOK ac e a c) (hbc : pairOK bc e b c) :
    ∃ i j k, cost ab ac bc a b c i j k≤17 := by
  have h := checked ab ac bc d hd
  unfold checkGraph at h
  dsimp only at h
  rw [← edges] at h
  have ha := List.all_eq_true.mp h a ra
  have hb := List.all_eq_true.mp ha b rb
  rw [if_pos hab] at hb
  have hc := List.all_eq_true.mp hb c rc
  have gd : good ab ac bc a b c=true := by
    simpa only [decide_eq_true (show regionOK e d a b c ∧ pairOK ac e a c ∧ pairOK bc e b c from ⟨region,hac,hbc⟩),
      Bool.not_true,Bool.false_or] using hc
  unfold good at gd
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp gd
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hj
  exact ⟨i,j,k,of_decide_eq_true hk⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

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

/-- In the five-high triple/pair configuration on 22 vertices with 87
edges, overlap four always admits a cut losing at most seventeen edges. -/
theorem four_overlap_cut (ok : B.Valid G) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9) (m : B.F.card=4) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  by_contra bad
  have adm := B.admissible G ok ht order mass cap bad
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
  change FiveHighParts.deficit G B.P+d+3≤4 at left
  change FiveHighParts.deficit G B.Q+d+2≤4 at right
  have hd : d≤1 := by omega
  have edges := adm.edgeBalance
  rw [m,sum3,ax,ay,az] at edges
  change 2*e+16*4=100+(bit ab+bit ac+(bit ab+bit bc)+(bit ac+bit bc))+2*d at edges
  have ee : e=18+bit ab+bit ac+bit bc+d := by omega
  have ins (t : V) (mem : t∈B.K) (dt : (r t).d≤1) : r t∈rows e (FiveHighParts.attachments G B.K t) := by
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
    dsimp only [regionOK]; exact ⟨by omega,by omega,by omega,by omega,dsum⟩
  obtain ⟨i,j,k,small⟩ := find_cut ab ac bc d e (r x) (r y) (r z) hd ee ra rb rc regional (pair x y) (pair x z) (pair y z)
  obtain ⟨color,h⟩ := lift G B ok m x y z sum3 xy xz yz i j k
  change lossOn G univ color=2*cost ab ac bc (r x) (r y) (r z) i j k at h
  exact bad ⟨color,by omega⟩

/-- Any remaining obstruction at five degree-nine vertices has overlap
five and fails the sparse-remainder bound. -/
theorem remaining_overlap_five (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ T : FiveHighParts V, T.Valid G ∧ T.Admissible G ∧ T.F.card=5 ∧
    8≤2*(G.induce (T.K : Set V)).edgeFinset.card+FiveHighParts.deficit G T.K := by
  obtain ⟨T,ok,adm,_⟩ := five_high_profile_obstruction_87 G ht order mass cap five bad
  rcases ok.overlap with four|five
  · exact (bad (four_overlap_cut G T ok ht order mass cap four)).elim
  refine ⟨T,ok,adm,five,?_⟩
  by_contra! thin
  exact bad (T.sparse_remainder_cut G ok ht order mass cap five (Or.inr (by omega)))

#print axioms four_overlap_cut
#print axioms remaining_overlap_five

end Erdos23FourOverlap
