import AdjacentNine
import SixRows87

namespace Erdos23SixHigh
private theorem memRows (m : ℕ) (a : Row) (hf : a.f≤m) (hp : a.p<10-m) (hq : a.q<10-m) : a∈rows m := by
  apply List.mem_flatMap.mpr; refine ⟨a.f,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.p,List.mem_range.mpr hp,?_⟩
  exact List.mem_map.mpr ⟨a.q,List.mem_range.mpr hq,rfl⟩

private theorem pairColors (g : ℕ) (edge : g=0 ∨ g=1) (a b : Row)
    (ha : a∈pairRows g) (hb : b∈pairRows g) (ok : pairOK g a b) :
    ∃ f x y, 12+attach a f x+attach b f y+g*same x y≤17 := by
  have h : pairCheck g=true := edge.elim (fun e => e ▸ pair_zero) (fun e => e ▸ pair_one)
  have hb' := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [decide_eq_true ok,Bool.not_true,Bool.false_or] at hb'
  obtain ⟨f,_,h⟩ := List.any_eq_true.mp hb'
  obtain ⟨x,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,_,h⟩ := List.any_eq_true.mp h
  exact ⟨f,x,y,of_decide_eq_true h⟩

private theorem pathColors (a b c : Row) (af : a.f≤5)
    (ha : a∈pathRows 2) (hb : b∈pathRows 1) (hc : c∈pathRows 1)
    (ab : a.f+b.f≤5) (ac : a.f+c.f≤5) (ok : pathOK a b c) :
    ∃ f x y z, 12+attach a f x+attach b f y+same x y+attach c f z+same x z≤17 := by
  have check (i : ℕ) (hi : i≤5) : pathSlice i=true := by
    interval_cases i
    · exact path_0
    · exact path_1
    · exact path_2
    · exact path_3
    · exact path_4
    · exact path_5
  have h := check _ af
  unfold pathSlice at h
  have aa := List.all_eq_true.mp h a (List.mem_filter.mpr ⟨ha,by simp⟩)
  have bb := List.all_eq_true.mp aa b (List.mem_filter.mpr ⟨hb,decide_eq_true ab⟩)
  have cc := List.all_eq_true.mp bb c (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc,decide_eq_true ac⟩,decide_eq_true ok.1⟩)
  simp only [decide_eq_true ok,Bool.not_true,Bool.false_or] at cc
  obtain ⟨f,_,hh⟩ := List.any_eq_true.mp cc
  obtain ⟨x,_,hh⟩ := List.any_eq_true.mp hh
  have bound := of_decide_eq_true hh
  have choose (r : Row) : ∃ k, attach r f k+same x k=min (attach r f false+same x false) (attach r f true+same x true) := by
    by_cases h : attach r f false+same x false≤attach r f true+same x true
    · exact ⟨false,(min_eq_left h).symm⟩
    · exact ⟨true,(min_eq_right (by omega)).symm⟩
  obtain ⟨y,ey⟩ := choose b; obtain ⟨z,ez⟩ := choose c
  exact ⟨f,x,y,z,by omega⟩


open Finset SimpleGraph Erdos23AdjacentNine
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

private noncomputable def row (x : V) : Row :=
  ⟨FiveHighParts.attachments G B.F x,FiveHighParts.attachments G B.P x,FiveHighParts.attachments G B.Q x⟩
private noncomputable def edge (x y : V) : ℕ := if G.Adj x y then 1 else 0

omit [Fintype V] in
private theorem edge_symm (x y : V) : edge G y x=edge G x y := by simp only [edge,G.adj_comm y x]

private theorem degreeSum (T : Finset V) (x : V) : FiveHighParts.attachments G T x=∑ y∈T, edge G x y := by
  classical
  have filt : T.filter (G.Adj x)=G.neighborFinset x∩T := by ext; simp [and_comm]
  simp [FiveHighParts.attachments,edge,filt]

private theorem uniform (none : ∀ f q u v k, 34<B.score G f q u v k 3) :
    34 < (∑ z∈B.K, FiveHighParts.attachments G B.K z)+2*B.crossEdges G := by
  have h := none false false true true (fun _ => true)
  have er (x) : (∑ y∈B.K, if G.Adj x y ∧ true=true then (1:ℕ) else 0)=FiveHighParts.attachments G B.K x := by
    rw [degreeSum]; simp [edge]
  simpa [FiveHighParts.score,show lossOn G B.K (fun _ => true)=(∑ x∈B.K, FiveHighParts.attachments G B.K x) from
    sum_congr rfl fun x _ => er x,FiveHighParts.crossEdges,FiveHighParts.attachments] using h

/-- With opposite colors on the two exclusive blocks, the six twin vertices
contribute twelve monochromatic edges after their colors are chosen. -/
private theorem fixed (ok : B.Valid G 3) (adm : B.Admissible G 3) (f : Bool) (k : V → Bool) :
    ∃ color, lossOn G univ color=lossOn G B.K k+2*(12+∑ x∈B.K,attach (row G B x) f (k x)) := by
  have term (x) :
      (if k x=f then 1 else 0)*(G.neighborFinset x∩B.F).card+
      (if k x=false then 1 else 0)*(G.neighborFinset x∩B.P).card+
      (if k x=true then 1 else 0)*(G.neighborFinset x∩B.Q).card=attach (row G B x) f (k x) := by
    cases k x <;> cases f <;> simp [attach,row,FiveHighParts.attachments]
  have sz := adm.side
  rcases ok.overlap with h|h
  · have pp : B.P.card=5 := by omega
    have qq := adm.otherSide.trans pp
    obtain ⟨color,real⟩ := B.realize G ok f true true false k
    refine ⟨color,real.trans ?_⟩
    simp only [FiveHighParts.score,Bool.true_eq_false,Bool.false_eq_true,if_false,zero_mul,zero_add,add_zero,term,h,pp,qq]
    cases f <;> rfl
  · have pp : B.P.card=4 := by omega
    have qq := adm.otherSide.trans pp
    obtain ⟨color,real⟩ := B.realize G ok f true (!f) (!f) k
    refine ⟨color,real.trans ?_⟩
    simp only [FiveHighParts.score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,h,pp,qq]
    cases f <;> rfl

omit [Fintype V] in
private theorem internal (T : Finset V) (k : V → Bool) :
    lossOn G T k=∑ x∈T,∑ y∈T, edge G x y*same (k x) (k y) := by
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  change (if G.Adj x y ∧ k x=k y then 1 else 0)=_
  by_cases h : G.Adj x y <;> simp [edge,same,h]


/-- When the two neighborhoods meet in four vertices, two low vertices
remain outside their union. Their attachment counts determine a cut. -/
theorem overlap_four (ok : B.Valid G 3) (adm : B.Admissible G 3) (m : B.F.card=4) :
    ∃ color, lossOn G univ color≤34 := by
  classical
  by_contra bad
  have none (f q u v k) : 34<B.score G f q u v k 3 := by
    obtain ⟨c,h⟩ := B.realize G ok f q u v k
    by_contra! small; exact bad ⟨c,h.trans_le small⟩
  have sz := adm.side; have pp : B.P.card=5 := by omega
  have qq := adm.otherSide.trans pp
  have size : B.K.card=2 := by have := adm.remainder; omega
  obtain ⟨x,y,xy,parts⟩ := card_eq_two.mp size
  have hx : x∈B.K := parts ▸ by simp
  have hy : y∈B.K := parts ▸ by simp
  have sum2 (h : V → ℕ) : (∑ z∈B.K,h z)=h x+h y := by rw [parts]; simp [xy]
  let r := row G B
  let g := edge G x y
  let e := B.crossEdges G
  let d := FiveHighParts.deficit G B.K
  have bit : g=0 ∨ g=1 := by by_cases h : G.Adj x y <;> simp [g,edge,h]
  have dx : FiveHighParts.attachments G B.K x=g := by rw [degreeSum,sum2]; simp [edge,g]
  have dy : FiveHighParts.attachments G B.K y=g := by rw [degreeSum,sum2,edge_symm G x y]; simp [edge,g]
  have totalD : (8-G.degree x)+(8-G.degree y)=d := (sum2 (fun t => 8-G.degree t)).symm
  have lx := adm.localDegree x hx; have ly := adm.localDegree y hy
  rw [dx] at lx; rw [dy] at ly
  change (8-G.degree x)+(r x).f+(r x).p+(r x).q+g=8 at lx
  change (8-G.degree y)+(r y).f+(r y).p+(r y).q+g=8 at ly
  have dd : 16-((r x).sum+(r y).sum+2*g)=d := by dsimp only [Row.sum]; omega
  have bal := adm.edgeBalance; rw [m,sum2,dx,dy] at bal
  change 2*e+16*4=98+(g+g)+2*d at bal
  have ee : 17+d+g=e := by omega
  have un := uniform G B none; rw [sum2,dx,dy] at un; change 34<g+g+2*e at un
  have bl := adm.leftBudget; have br := adm.rightBudget
  rw [m] at bl br
  change FiveHighParts.deficit G B.P+d+3≤5 at bl
  change FiveHighParts.deficit G B.Q+d+3≤5 at br
  have pl := adm.leftDegree; have qr := adm.rightDegree
  rw [pp,sum2] at pl; rw [qq,sum2] at qr
  change FiveHighParts.deficit G B.P+e+((r x).p+(r y).p)=25 at pl
  change FiveHighParts.deficit G B.Q+e+((r x).q+(r y).q)=25 at qr
  have rect (t) : e+(r t).p*(r t).q≤25 := by
    have h := adm.missing t; rw [pp,qq] at h; exact h
  have rx := rect x; have ry := rect y
  have ins (t) (sum : 6≤(r t).sum+g ∧ (r t).sum+g≤8) : r t∈pairRows g := by
    have bound (T : Finset V) : FiveHighParts.attachments G T t≤T.card := card_le_card inter_subset_right
    have p : (r t).p≤5 := (bound B.P).trans_eq pp
    have q : (r t).q≤5 := (bound B.Q).trans_eq qq
    have fr : (r t).f≤4 := (bound B.F).trans_eq m
    have h := rect t
    exact List.mem_filter.mpr ⟨memRows 4 _ fr (by omega) (by omega),decide_eq_true ⟨sum.1,sum.2,by omega⟩⟩
  have ra := ins x (by dsimp only [Row.sum]; omega)
  have rb := ins y (by dsimp only [Row.sum]; omega)
  have both : pairOK g (r x) (r y) := by
    unfold pairOK; dsimp only; rw [dd,ee]
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,rx,ry,?_⟩
    intro one
    have adj : G.Adj x y := by by_contra no; simp [g,edge,no] at one
    have h := adm.alongEdge x y adj; rw [m,pp,qq] at h; exact h
  obtain ⟨f,i,j,bound⟩ := pairColors g bit (r x) (r y) ra rb both
  let k (z : V) := if z=x then i else j
  have kx : k x=i := by simp [k]
  have ky : k y=j := by simp [k,xy.symm]
  have inside : lossOn G B.K k=2*(g*same i j) := by
    rw [internal]; simp only [sum2,kx,ky,edge_symm G x y]
    have diag (v : V) : edge G v v=0 := by simp [edge]
    have rev : same j i=same i j := by simp only [same,@eq_comm Bool j i]
    rw [diag x,diag y,rev]; dsimp only [g]; omega
  obtain ⟨c,h⟩ := fixed G B ok adm f k
  rw [inside,sum2,kx,ky] at h
  change lossOn G univ c=2*(g*same i j)+2*(12+(attach (r x) f i+attach (r y) f j)) at h
  exact bad ⟨c,by omega⟩

#print axioms overlap_four


private theorem residualPath (T : Finset V) (size : T.card=3) (ht : G.CliqueFree 3)
    (volume : 3≤∑ z∈T,FiveHighParts.attachments G T z) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ T={x,y,z} ∧ G.Adj x y ∧ G.Adj x z ∧ ¬G.Adj y z := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,parts⟩ := card_eq_three.mp size
  have sum3 (h : V → ℕ) : (∑ t∈T,h t)=h a+h b+h c := by rw [parts]; simp [ab,ac,bc,Nat.add_assoc]
  have v := volume
  simp only [degreeSum,sum3] at v
  have tri (u : G.Adj a b) (w : G.Adj a c) : ¬G.Adj b c :=
    fun h => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨u,w,h⟩)
  have flip : T={b,a,c} := parts.trans (by ext; simp only [mem_insert,mem_singleton]; tauto)
  have rot : T={c,a,b} := parts.trans (by ext; simp only [mem_insert,mem_singleton]; tauto)
  by_cases u : G.Adj a b <;> by_cases w : G.Adj a c <;> by_cases h : G.Adj b c
  all_goals first
    | exact False.elim (tri u w h)
    | exact ⟨a,b,c,ab,ac,bc,parts,u,w,h⟩
    | exact ⟨b,a,c,ab.symm,bc,ac,flip,u.symm,h,w⟩
    | exact ⟨c,a,b,ac.symm,bc.symm,ab,rot,w.symm,h.symm,u⟩
    | simp [edge,G.adj_comm b a,G.adj_comm c a,G.adj_comm c b,u,w,h] at v

/-- With five common neighbors, failure of the constant coloring makes the
exclusive blocks complete to each other and the three residual vertices a path. -/
theorem overlap_five (ok : B.Valid G 3) (adm : B.Admissible G 3) (ht : G.CliqueFree 3) (m : B.F.card=5) :
    ∃ color, lossOn G univ color≤34 := by
  classical
  by_contra bad
  have none (f q u v k) : 34<B.score G f q u v k 3 := by
    obtain ⟨c,h⟩ := B.realize G ok f q u v k
    by_contra! small; exact bad ⟨c,h.trans_le small⟩
  have sz := adm.side
  have pp : B.P.card=4 := by omega
  have qq := adm.otherSide.trans pp
  have size : B.K.card=3 := by have := adm.remainder; omega
  let r := row G B
  let e := B.crossEdges G
  have un := uniform G B none
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<B.K.card by omega)
  have rect := adm.missing w; rw [pp,qq] at rect
  have capE : e≤16 := (Nat.le_add_right _ _).trans rect
  change 34<(∑ z∈B.K, FiveHighParts.attachments G B.K z)+2*e at un
  obtain ⟨x,y,z,xy,xz,yz,parts,ax,az,notYZ⟩ := residualPath G B.K size ht (by omega)
  have hx : x∈B.K := parts ▸ by simp
  have hy : y∈B.K := parts ▸ by simp
  have hz : z∈B.K := parts ▸ by simp
  have sum3 (h : V → ℕ) : (∑ t∈B.K,h t)=h x+h y+h z := by rw [parts]; simp [xy,xz,yz,Nat.add_assoc]
  have dx : FiveHighParts.attachments G B.K x=2 := by rw [degreeSum,sum3]; simp [edge,ax,az]
  have dy : FiveHighParts.attachments G B.K y=1 := by rw [degreeSum,sum3]; simp [edge,ax.symm,notYZ]
  have dz : FiveHighParts.attachments G B.K z=1 := by rw [degreeSum,sum3]; simp [edge,az.symm,G.adj_comm z y,notYZ]
  rw [sum3,dx,dy,dz] at un
  have full : e=16 := by omega
  let d := FiveHighParts.deficit G B.K
  have bal := adm.edgeBalance; rw [m,sum3,dx,dy,dz] at bal
  change 2*e+16*5=98+(2+1+1)+2*d at bal
  have deficitFive : d=5 := by omega
  have dt : (8-G.degree x)+(8-G.degree y)+(8-G.degree z)=d := (sum3 (fun t => 8-G.degree t)).symm
  have localD (t) (mem : t∈B.K) : (8-G.degree t)+(r t).sum+FiveHighParts.attachments G B.K t=8 := by
    have h := adm.localDegree t mem
    change 8-G.degree t+(r t).f+(r t).p+(r t).q+FiveHighParts.attachments G B.K t=8 at h
    dsimp only [Row.sum]; omega
  have lx := localD x hx; have ly := localD y hy; have lz := localD z hz
  rw [dx] at lx; rw [dy] at ly; rw [dz] at lz
  have total : (r x).sum+(r y).sum+(r z).sum=15 := by omega
  have capRow (T : Finset V) (t : V) : FiveHighParts.attachments G T t≤T.card := card_le_card inter_subset_right
  have fr (t) : (r t).f≤5 := (capRow B.F t).trans_eq m
  have ins (t : V) (k : ℕ) (deg : (r t).sum+k≤8) : r t∈pathRows k := by
    have p : (r t).p≤4 := (capRow B.P t).trans_eq pp
    have q : (r t).q≤4 := (capRow B.Q t).trans_eq qq
    have re := adm.missing t; rw [pp,qq] at re
    change e+(r t).p*(r t).q≤16 at re
    exact List.mem_filter.mpr ⟨memRows 5 _ (fr t) (by omega) (by omega),decide_eq_true ⟨by omega,deg⟩⟩
  have pl := adm.leftDegree; have qr := adm.rightDegree; have ff := adm.commonDegree
  rw [pp,sum3] at pl; rw [qq,sum3] at qr; rw [m,sum3] at ff
  change _+e+((r x).p+(r y).p+(r z).p)=20 at pl
  change _+e+((r x).q+(r y).q+(r z).q)=20 at qr
  change _+((r x).f+(r y).f+(r z).f)=10 at ff
  have hxy := (adm.alongEdge x y ax).1; rw [m] at hxy
  have hxz := (adm.alongEdge x z az).1; rw [m] at hxz
  obtain ⟨f,i,j,l,bound⟩ := pathColors (r x) (r y) (r z) (fr x) (ins x 2 (by omega))
    (ins y 1 (by omega)) (ins z 1 (by omega)) hxy hxz ⟨total,by omega,by omega,by omega⟩
  let k (t : V) := if t=x then i else if t=y then j else l
  have kx : k x=i := by simp [k]
  have ky : k y=j := by simp [k,xy.symm]
  have kz : k z=l := by simp [k,xz.symm,yz.symm]
  have inside : lossOn G B.K k=2*(same i j+same i l) := by
    rw [internal]; simp only [sum3,kx,ky,kz]
    have diag (t : V) : edge G t t=0 := by simp [edge]
    rw [diag x,diag y,diag z]
    simp only [edge,G.adj_comm y x,G.adj_comm z x,G.adj_comm z y,ax,az,notYZ,
      if_true,if_false,one_mul,zero_mul,zero_add,add_zero]
    have rev (u v) : same v u=same u v := by simp only [same,@eq_comm Bool v u]
    rw [rev i j,rev i l]; omega
  obtain ⟨c,h⟩ := fixed G B ok adm f k
  rw [inside,sum3,kx,ky,kz] at h
  change lossOn G univ c=2*(same i j+same i l)+2*(12+(attach (r x) f i+attach (r y) f j+attach (r z) f l)) at h
  exact bad ⟨c,by omega⟩

#print axioms overlap_five

omit B in
/-- Every triangle-free graph on 22 vertices with 87 edges, maximum degree at
most nine, and six vertices of degree nine admits a seventeen-deletion cut. -/
theorem six_nines_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) :
    ∃ c : V → Bool, lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨T,ok,adm,_⟩ := six_high_profile_obstruction_87 G ht order mass cap six bad
  exact bad (ok.overlap.elim (overlap_four G T ok adm) (overlap_five G T ok adm ht))

#print axioms six_nines_cut_87

end Erdos23SixHigh
