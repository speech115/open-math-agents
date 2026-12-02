import TripleClass86

/-! Cuts about two repeated degree-nine neighbourhoods in the 86-edge stratum. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Repeated86
open private Independent mask mask_add neighbor_independent independent_zero volume_union
  general_cut split_row_coloring FiveHighParts.missing_cross FiveHighParts.induced_volume deficit_identity from AdjacentNine
open private TripleClass86.distinct_bound from TripleClass86
open private CloseRows86.not_seven from CloseRows86
open private FivePoint86.common_of_nonedge from FivePoint86
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev A := univ.filter fun i => G.degree i=9
private noncomputable abbrev N (i : V) := G.neighborFinset i
private noncomputable abbrev C (a : V) := (A G).filter fun i => N G i=N G a
private noncomputable abbrev m (a b : V) := (N G a∩N G b).card
private noncomputable abbrev K (a b : V) := (A G)ᶜ\(N G a∪N G b)
private noncomputable abbrev g (T : Finset V) := (G.induce (T : Set V)).edgeFinset.card
private noncomputable abbrev q (a b x : V) := (N G x∩(N G b\N G a)).card
private noncomputable abbrev cost (a x : V) := min (m G x a) (9-m G x a)
private structure Obs : Prop where
  ht : G.CliqueFree 3
  order : Fintype.card V=22
  mass : G.edgeFinset.card=86
  cap : ∀ i,G.degree i≤9
  six : (A G).card=6
  bad : ¬∃ c : V → Bool,lossOn G univ c≤34

private theorem ns {i : V} (d : G.degree i=9) : (N G i).card=9 := (G.card_neighborFinset_eq_degree _).trans d
private theorem deg {i : V} (h : i∈A G) : G.degree i=9 := (mem_filter.mp h).2
private theorem lows (o : Obs G) {i : V} (d : G.degree i=9) : N G i⊆(A G)ᶜ := by
  have ia := (obstruction_profile G o.ht o.order o.cap o.bad).1
  exact fun x h => mem_compl.mpr fun ax => ia i (mem_filter.mpr ⟨mem_univ _,d⟩) x ax ((G.mem_neighborFinset _ _).mp h)

private theorem rem_size (o : Obs G) {a b : V} (da : G.degree a=9) (db : G.degree b=9) :
    (K G a b).card+2=m G a b := by
  let W := N G a∪N G b
  have sub : W⊆(A G)ᶜ := union_subset (lows G o da) (lows G o db)
  have fit := card_le_card sub; rw [card_compl,o.order,o.six] at fit
  have sz := card_union_add_card_inter (N G a) (N G b)
  rw [ns G da,ns G db] at sz
  change W.card+m G a b=9+9 at sz
  change ((A G)ᶜ\W).card+2=m G a b
  rw [card_sdiff_of_subset sub,card_compl,o.order,o.six]; omega

/-- Colour the neighbourhood of a against its low complement, then assign
every high vertex the cheaper colour independently. -/
private theorem root_cost (o : Obs G) {a b : V} (da : G.degree a=9) (db : G.degree b=9) :
    18≤g G (K G a b)+(∑ x∈K G a b,q G a b x)+(∑ i∈A G,cost G a i) := by
  let S := N G a
  let Q := N G b\S
  let D := K G a b
  let T := (A G)ᶜ\S
  have part : Q∪D=T := by
    ext x; simp only [Q,D,K,T,mem_union,mem_sdiff,mem_compl]
    have low := @lows _ _ G o b db x
    simp only [mem_compl] at low
    tauto
  have qs : Disjoint Q D := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_union_right _ (mem_sdiff.mp h).1)
  have sq : Disjoint S T := Finset.disjoint_left.mpr fun _ s t => (mem_sdiff.mp t).2 s
  have all : S∪T=(A G)ᶜ := union_sdiff_of_subset (lows G o da)
  have ind (i : V) : Independent G (N G i) := fun x hx y hy => neighbor_independent G o.ht i x y hx hy
  have ia := (obstruction_profile G o.ht o.order o.cap o.bad).1
  have sep : Disjoint (S∪T) (A G) := all ▸ disjoint_compl_left
  obtain ⟨color,eq⟩ := split_row_coloring G S T (A G) sq sep (ind a) ia
  rw [all,union_comm,union_compl] at eq
  have fail : 34<lossOn G univ color := by by_contra! h; exact o.bad ⟨color,h⟩
  have row (i) (hi : i∈A G) : min (mask G S i).card (mask G T i).card=cost G a i := by
    have sz := mask_add G i S T sq
    have li := lows G o (deg G hi)
    rw [all,show mask G (A G)ᶜ i=N G i from inter_eq_left.mpr li,ns G (deg G hi)] at sz
    change min (mask G S i).card (mask G T i).card=min (mask G S i).card (9-(mask G S i).card)
    rw [show (mask G T i).card=9-(mask G S i).card by omega]
  rw [sum_congr rfl row] at eq
  have qi : Independent G Q := fun x hx y hy => ind b x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have vol := volume_union G Q D qs
  rw [part,independent_zero G Q qi] at vol
  have vd : (∑ x∈D,(mask G D x).card)=2*g G D := FiveHighParts.induced_volume G D
  rw [vd] at vol
  change (∑ x∈T,(mask G T x).card)=0+2*g G D+2*(∑ x∈D,q G a b x) at vol
  rw [vol] at eq; change 18≤g G D+(∑ x∈D,q G a b x)+(∑ i∈A G,cost G a i)
  change lossOn G univ color=0+2*g G D+2*(∑ x∈D,q G a b x)+2*(∑ i∈A G,cost G a i) at eq
  omega

private theorem two_each (o : Obs G) {a : V} (da : G.degree a=9) (two : 2≤(C G a).card) : (C G a).card=2 := by
  by_contra ne
  exact o.bad (TripleClass86.triple_neighbourhood_cut G o.ht o.order o.mass o.cap o.six a da (show 3≤(C G a).card by omega))

private theorem other_cost (o : Obs G) {a b : V} (da : G.degree a=9) (db : G.degree b=9)
    (different : N G a≠N G b) (ta : 2≤(C G a).card) (tb : 2≤(C G b).card) :
    let E := A G\(C G a∪C G b)
    E.card=2 ∧
    (∑ i∈A G,cost G a i)=2*min (m G a b) (9-m G a b)+(∑ i∈E,cost G a i) ∧
    (∑ i∈E,cost G a i)≤8 := by
  intro E
  have sep : Disjoint (C G a) (C G b) := Finset.disjoint_left.mpr fun _ x y => different ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  let U := C G a∪C G b
  have sub : U⊆A G := union_subset (filter_subset _ _) (filter_subset _ _)
  have sa := two_each G o da ta; have sb := two_each G o db tb
  have sz : E.card=2 := by dsimp only [E]; rw [card_sdiff_of_subset sub,card_union_of_disjoint sep,sa,sb,o.six]
  have off (i) (hi : i∈C G a) : cost G a i=0 := by
    simp [cost,m,(mem_filter.mp hi).2,ns G da]
  have val (i) (hi : i∈C G b) : cost G a i=min (m G a b) (9-m G a b) := by
    simp only [cost,m,(mem_filter.mp hi).2,inter_comm (N G b) (N G a)]
  have split : (∑ i∈A G,cost G a i)=(∑ i∈U,cost G a i)+(∑ i∈E,cost G a i) := by
    rw [←sum_union (show Disjoint U E from disjoint_sdiff),union_sdiff_of_subset sub]
  dsimp only [U] at split
  rw [sum_union sep,sum_eq_zero off,sum_congr rfl val,sum_const,sb,Nat.nsmul_eq_mul,zero_add] at split
  have small (i) (_hi : i∈E) : cost G a i≤4 := by unfold cost; omega
  have bound := sum_le_sum small; rw [sum_const,sz,Nat.nsmul_eq_mul] at bound
  exact ⟨sz,split,by omega⟩

/-- Necessary row bounds around each repeated root. They keep the actual
contributions of the two high vertices outside the two twin classes. -/
theorem repeated_root_budget (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (different : G.neighborFinset a≠G.neighborFinset b) :
    let A := univ.filter fun i => G.degree i=9
    let N (i : V) := G.neighborFinset i
    let C (i : V) := A.filter fun j => N j=N i
    let E := A\(C a∪C b)
    let K := Aᶜ\(N a∪N b)
    let n := (N a∩N b).card
    let q := ∑ k∈K,(N k∩(N b\N a)).card
    let t := ∑ i∈E,min (N i∩N a).card (9-(N i∩N a).card)
    2≤(C a).card → 2≤(C b).card →
      K.card+2=n ∧ E.card=2 ∧ ((N a∪N b)∪(C a∪C b))ᶜ.card=n ∧ t≤8 ∧
      18≤(G.induce (K : Set V)).edgeFinset.card+q+2*min n (9-n)+t := by
  intro A N C E K n q t ta tb
  let o : Obs G := ⟨ht,order,mass,cap,six,bad⟩
  obtain ⟨sz,split,lim⟩ := other_cost G o da db different ta tb
  have bound := root_cost G o da db
  rw [split] at bound
  change 18≤g G K+q+(2*min n (9-n)+t) at bound
  have dsize : K.card+2=n := rem_size G o da db
  have wl : N a∪N b⊆Aᶜ := union_subset (lows G o da) (lows G o db)
  have hl : C a∪C b⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have epart : ((N a∪N b)∪(C a∪C b))ᶜ=K∪E := by
    ext x
    simp only [mem_compl,mem_union,K,E,mem_sdiff]
    have low : x∈N a ∨ x∈N b → x∉A := fun h => mem_compl.mp (wl (mem_union.mpr h))
    have high : x∈C a ∨ x∈C b → x∈A := fun h => hl (mem_union.mpr h)
    clear * - low high
    tauto
  have de : Disjoint K E := Finset.disjoint_left.mpr (fun _ k e => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp e).1)
  have total : ((N a∪N b)∪(C a∪C b))ᶜ.card=n := by rw [epart,card_union_of_disjoint de,sz]; exact dsize
  refine ⟨dsize,sz,total,lim,?_⟩
  change 18≤g G K+q+2*min n (9-n)+t
  simpa only [Nat.add_assoc] using bound

/-- Two repeated degree-nine neighbourhoods meeting in three points give a
seventeen-edge cut, even without maximality. -/
theorem overlap_three_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (three : (G.neighborFinset a∩G.neighborFinset b).card=3)
    (ta : 2≤((univ.filter fun i => G.degree i=9).filter (fun i => G.neighborFinset i=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun i => G.degree i=9).filter (fun i => G.neighborFinset i=G.neighborFinset b)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let o : Obs G := ⟨ht,order,mass,cap,six,bad⟩
  have different : N G a≠N G b := by
    intro eq
    change m G a b=3 at three
    unfold m at three; rw [eq,inter_self,ns G db] at three; omega
  have swap : m G b a=3 := by simpa only [m,N,inter_comm] using three
  let D := K G a b
  have size := rem_size G o da db
  change D.card+2=m G a b at size
  have m3 : m G a b=3 := three
  rw [m3] at size
  obtain ⟨z,hz⟩ := card_eq_one.mp (show D.card=1 by omega)
  have other : K G b a=D := by unfold D K; rw [union_comm]
  have g0 : g G D=0 := by
    have ind : Independent G D := by
      intro i hi j hj; rw [hz,mem_singleton] at hi hj
      rw [hi,hj]; exact G.loopless.irrefl z
    have vol : (∑ i∈D,(mask G D i).card)=2*g G D := FiveHighParts.induced_volume G D
    have zero := independent_zero G D ind; omega
  have need (i j : V) (di : G.degree i=9) (dj : G.degree j=9) (neq : N G i≠N G j)
      (x3 : m G i j=3) (ti : 2≤(C G i).card) (tj : 2≤(C G j).card) (rem : K G i j=D) : 4≤q G i j z := by
    have lim := root_cost G o di dj
    obtain ⟨_,sum,upper⟩ := other_cost G o di dj neq ti tj
    rw [sum,x3,rem,g0] at lim
    have count : (∑ x∈D,q G i j x)=q G i j z := by rw [hz,sum_singleton]
    rw [count] at lim; omega
  have left := need b a db da different.symm swap tb ta other
  have right := need a b da db different three ta tb rfl
  let B : FiveHighParts V := ⟨N G a,N G b,C G a,C G b⟩
  have missing := ((FiveHighParts.missing_cross G B) ht z).1
  have bal := SevenPairs86.high_pair_balance_86 G ht order mass cap bad a b da db different
  have qsize := bal.2.2.1
  have floor := bal.2.2.2.2.2.1
  change B.Q.card+m G b a=9 at qsize; rw [swap] at qsize
  have psize := bal.2.1; change B.P.card=B.Q.card at psize
  change 8*B.Q.card+_≤(A G).card+2*B.crossEdges G at floor
  rw [o.six] at floor
  change B.crossEdges G+q G b a z*q G a b z≤B.P.card*B.Q.card at missing
  have prod := Nat.mul_le_mul left right
  rw [show B.P.card=6 by omega,show B.Q.card=6 by omega] at missing
  omega

/-- The two repeated neighbourhoods can intersect in only four or five
points in an obstruction of order 22 and size 86. -/
theorem repeated_pair_four_or_five (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun i => G.degree i=9).filter (fun i => G.neighborFinset i=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun i => G.degree i=9).filter (fun i => G.neighborFinset i=G.neighborFinset b)).card) :
    (G.neighborFinset a∩G.neighborFinset b).card=4 ∨ (G.neighborFinset a∩G.neighborFinset b).card=5 := by
  have t := TripleClass86.repeated_pair_overlap G ht order mass cap six bad a b da db diff ta tb
  exact t.resolve_left (fun x => bad (overlap_three_cut G ht order mass cap six a b da db x ta tb))

set_option maxHeartbeats 650000 in
/-- In a maximal graph the two exclusive parts see each other precisely when
their residual rows are disjoint. Every common vertex sees an independent
dominating set in the residual graph. These data determine its entire row
and both exclusive parts' rows. -/
theorem maximal_pair_rows (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (a b : V) :
    let N (i : V) := G.neighborFinset i
    let C (v : V) := (univ.filter fun i => G.degree i=9).filter fun i => N i=N v
    let F := N a∩N b
    let P := N a\N b
    let Q := N b\N a
    let T := ((N a∪N b)∪(C a∪C b))ᶜ
    let row (i : V) := N i∩T
    (∀ p∈P,∀ q∈Q,G.Adj p q ↔ Disjoint (row p) (row q)) ∧
    (∀ f∈F,N f=(C a∪C b)∪row f ∧
      (∀ i∈row f,∀ j∈row f,¬G.Adj i j) ∧
      ∀ t∈T,t∉row f → ∃ u∈row f,G.Adj t u) ∧
    (∀ p∈P,N p=(C a∪row p)∪Q.filter (fun q => Disjoint (row p) (row q))) ∧
    (∀ q∈Q,N q=(C b∪row q)∪P.filter (fun p => Disjoint (row p) (row q))) := by
  classical
  intro N C F P Q T row
  have twin (v j : V) (hj : j∈C v) : N j=N v := (mem_filter.mp hj).2
  have flip (v j : V) : v∈N j ↔ j∈N v := by simp [N,G.adj_comm v j]
  have inside (j : V) : j∈T ↔ (j∉N a ∧ j∉N b) ∧ (j∉C a ∧ j∉C b) := by simp [T,and_assoc]
  have outsider {i j : V} (ti : i∈T) (edge : G.Adj i j) : j∉C a ∧ j∉C b := by
    have hit : i∈N j := (G.mem_neighborFinset _ _).mpr edge.symm
    exact ⟨fun ca => ((inside i).mp ti).1.1 (twin a j ca ▸ hit),
      fun cb => ((inside i).mp ti).1.2 (twin b j cb ▸ hit)⟩
  have common (i j : V) (ne : i≠j) (no : ¬G.Adj i j) := FivePoint86.common_of_nonedge G sat ne no
  have ind (v : V) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have cross (p) (hp : p∈P) (q) (hq : q∈Q) : G.Adj p q ↔ Disjoint (row p) (row q) := by
    constructor
    · intro edge
      exact Finset.disjoint_left.mpr (fun i x y => neighbor_independent G sat.prop i p q
        ((flip i p).mp (mem_inter.mp x).1) ((flip i q).mp (mem_inter.mp y).1) edge)
    · intro noCommon; by_contra no
      have ne : p≠q := fun eq => (mem_sdiff.mp hp).2 (eq ▸ (mem_sdiff.mp hq).1)
      obtain ⟨w,wp,wq⟩ := common p q ne no
      have ps := (mem_sdiff.mp hp).1; have qr := (mem_sdiff.mp hq).1
      have ca : w∉C a := fun h => (mem_sdiff.mp hq).2 (twin a w h ▸ (G.mem_neighborFinset _ _).mpr wq.symm)
      have cb : w∉C b := fun h => (mem_sdiff.mp hp).2 (twin b w h ▸ (G.mem_neighborFinset _ _).mpr wp.symm)
      have wt := (inside w).mpr ⟨⟨fun h => ind a p ps w h wp,fun h => ind b q qr w h wq⟩,ca,cb⟩
      exact Finset.disjoint_left.mp noCommon (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wp,wt⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wq,wt⟩)
  have fr (f) (hf : f∈F) : N f=(C a∪C b)∪row f := by
    ext x; constructor
    · intro xf
      by_cases h : x∈C a∪C b
      · exact mem_union_left _ h
      have edge := (G.mem_neighborFinset _ _).mp xf
      have off : x∉N a∪N b := fun w => (mem_union.mp w).elim
        (fun ha => ind a f (mem_inter.mp hf).1 x ha edge) (fun hb => ind b f (mem_inter.mp hf).2 x hb edge)
      exact mem_union_right _ (mem_inter.mpr ⟨xf,mem_compl.mpr (fun p => (mem_union.mp p).elim off h)⟩)
    · intro h
      rcases mem_union.mp h with c|r
      · rcases mem_union.mp c with p|q
        · exact (flip f x).mp ((twin a x p).symm ▸ (mem_inter.mp hf).1)
        · exact (flip f x).mp ((twin b x q).symm ▸ (mem_inter.mp hf).2)
      · exact (mem_inter.mp r).1
  refine ⟨cross,?_,?_,?_⟩
  · intro f hf
    refine ⟨fr f hf,(fun i hi j hj => ind f i (mem_inter.mp hi).1 j (mem_inter.mp hj).1),?_⟩
    intro t ht no
    have ne : f≠t := fun e => ((inside t).mp ht).1.1 (e ▸ (mem_inter.mp hf).1)
    have nt : ¬G.Adj f t := fun ed => no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ed,ht⟩)
    obtain ⟨u,fu,tu⟩ := common f t ne nt
    have uf : u∈N f := (G.mem_neighborFinset _ _).mpr fu
    rw [fr f hf] at uf
    have oc := outsider ht tu
    exact ⟨u,(mem_union.mp uf).resolve_left (fun h => (mem_union.mp h).elim oc.1 oc.2),tu⟩
  · intro p hp
    ext i; constructor
    · intro hi
      have edge := (G.mem_neighborFinset _ _).mp hi
      have na : i∉N a := fun h => ind a p (mem_sdiff.mp hp).1 i h edge
      have nb : i∉C b := fun h => (mem_sdiff.mp hp).2 (twin b i h ▸ (flip i p).mp hi)
      by_cases ic : i∈C a
      · exact mem_union_left _ (mem_union_left _ ic)
      by_cases ib : i∈N b
      · have q : i∈Q := mem_sdiff.mpr ⟨ib,na⟩
        exact mem_union_right _ (mem_filter.mpr ⟨q,(cross p hp i q).mp edge⟩)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi,(inside i).mpr ⟨⟨na,ib⟩,ic,nb⟩⟩))
    · intro h; rcases mem_union.mp h with x|y
      · rcases mem_union.mp x with ca|r
        · exact (flip p i).mp ((twin a i ca).symm ▸ (mem_sdiff.mp hp).1)
        · exact (mem_inter.mp r).1
      · exact (G.mem_neighborFinset _ _).mpr ((cross p hp i (mem_filter.mp y).1).mpr (mem_filter.mp y).2)
  · intro q hq
    ext i; constructor
    · intro hi
      have edge := (G.mem_neighborFinset _ _).mp hi
      have nb : i∉N b := fun h => ind b q (mem_sdiff.mp hq).1 i h edge
      have na : i∉C a := fun h => (mem_sdiff.mp hq).2 (twin a i h ▸ (flip i q).mp hi)
      by_cases ic : i∈C b
      · exact mem_union_left _ (mem_union_left _ ic)
      by_cases isa : i∈N a
      · have p : i∈P := mem_sdiff.mpr ⟨isa,nb⟩
        exact mem_union_right _ (mem_filter.mpr ⟨p,(cross i p q hq).mp edge.symm⟩)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi,(inside i).mpr ⟨⟨isa,nb⟩,na,ic⟩⟩))
    · intro h; rcases mem_union.mp h with x|y
      · rcases mem_union.mp x with cb|r
        · exact (flip q i).mp ((twin b i cb).symm ▸ (mem_sdiff.mp hq).1)
        · exact (mem_inter.mp r).1
      · exact (G.mem_neighborFinset _ _).mpr (((cross i (mem_filter.mp y).1 q hq).mpr (mem_filter.mp y).2).symm)

/-- If one of the two remaining high vertices is isolated inside the residual
graph, its neighbourhood differs in exactly one point from one root's.
Its intersection with the other root has one more point than the root overlap. -/
theorem isolated_high_overlaps (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b i : V) (da : G.degree a=9) (db : G.degree b=9) (di : G.degree i=9)
    (diff : G.neighborFinset a≠G.neighborFinset b)
    (ia : G.neighborFinset i≠G.neighborFinset a) (ib : G.neighborFinset i≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let N (v : V) := G.neighborFinset v
    let C (v : V) := (univ.filter fun x => G.degree x=9).filter fun j => N j=N v
    let T := ((N a∪N b)∪(C a∪C b))ᶜ
    let n := (N a∩N b).card
    N i∩T=∅ → ((N i∩N a).card=8 ∧ (N i∩N b).card=n+1) ∨
      ((N i∩N b).card=8 ∧ (N i∩N a).card=n+1) := by
  classical
  intro N C T n iso
  let o : Obs G := ⟨sat.prop,order,mass,cap,six,bad⟩
  let W := N a∪N b
  let F := N a∩N b
  have high : i∈A G := mem_filter.mpr ⟨mem_univ _,di⟩
  have it : i∈T := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_compl.mp (lows G o da h) high
      · exact mem_compl.mp (lows G o db h) high
    · rcases mem_union.mp h with h|h
      · exact ia (mem_filter.mp h).2
      · exact ib (mem_filter.mp h).2
  have rows := (maximal_pair_rows G sat a b).2.1
  have fn : F⊆N i := by
    intro f hf
    by_contra no
    have off : i∉N f∩T := fun h => no ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm)
    obtain ⟨u,hu,iu⟩ := (rows f hf).2.2 i it off
    have hit : u∈N i∩T := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iu,(mem_inter.mp hu).2⟩
    rw [iso] at hit; simp at hit
  have nw : N i⊆W := by
    intro x hx
    by_contra no
    have nx : x∉C a∪C b := fun h => mem_compl.mp (lows G o di hx) ((mem_union.mp h).elim (fun p => (mem_filter.mp p).1) (fun p => (mem_filter.mp p).1))
    have xt : x∈T := mem_compl.mpr fun h => (mem_union.mp h).elim no nx
    have hit : x∈N i∩T := mem_inter.mpr ⟨hx,xt⟩
    rw [iso] at hit; simp at hit
  have unionEq : (N i∩N a)∪(N i∩N b)=N i := by rw [←inter_union_distrib_left]; exact inter_eq_left.mpr nw
  have interEq : (N i∩N a)∩(N i∩N b)=F := by
    ext x; constructor
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp (mem_inter.mp h).2).2⟩
    · intro h; exact mem_inter.mpr ⟨mem_inter.mpr ⟨fn h,(mem_inter.mp h).1⟩,mem_inter.mpr ⟨fn h,(mem_inter.mp h).2⟩⟩
  have sum := card_union_add_card_inter (N i∩N a) (N i∩N b)
  rw [unionEq,interEq,show (N i).card=9 from ns G di] at sum
  change 9+n=(N i∩N a).card+(N i∩N b).card at sum
  have ua : (N i∩N a).card≤8 := TripleClass86.distinct_bound G da di ia
  have ub : (N i∩N b).card≤8 := TripleClass86.distinct_bound G db di ib
  have na : (N i∩N a).card≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad a i da di
  have nb : (N i∩N b).card≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad b i db di
  have opts : n=4 ∨ n=5 := repeated_pair_four_or_five G sat.prop order mass cap six bad a b da db diff ta tb
  omega

private theorem degree_eight_budget (o : Obs G) (D : Finset V) (low : D⊆(A G)ᶜ)
    (eight : ∀ x∈D,G.degree x=8) :
    8*D.card≤14+2*g G D+2*(∑ i∈A G,(N G i∩D).card) := by
  let U := D∪A G
  have dj : Disjoint D (A G) := Finset.disjoint_left.mpr fun _ h => mem_compl.mp (low h)
  have va := volume_union G D (A G) dj
  have ia := (obstruction_profile G o.ht o.order o.cap o.bad).1
  have vd : (∑ x∈D,(mask G D x).card)=2*g G D := FiveHighParts.induced_volume G D
  rw [vd,independent_zero G _ ia,add_zero] at va
  have degrees : (∑ x∈U,G.degree x)=D.card*8+6*9 := by
    dsimp only [U]; rw [sum_union dj,sum_congr rfl eight,sum_congr rfl (fun i hi => deg G hi),sum_const,sum_const,o.six]
    simp only [Nat.nsmul_eq_mul]
  have tally (x) (_hx : x∈U) : (N G x\U).card+(mask G U x).card=G.degree x :=
    (card_sdiff_add_card_inter (N G x) U).trans (G.card_neighborFinset_eq_degree _)
  have s := sum_congr rfl tally
  rw [sum_add_distrib,degrees] at s
  have cut := general_cut G U
  rw [o.mass] at cut
  have fail : 34<lossOn G univ (fun x => decide (x∈U)) := by by_contra! yes; exact o.bad ⟨_,yes⟩
  change (∑ x∈U,(mask G U x).card)=2*g G D+2*(∑ i∈A G,(N G i∩D).card) at va
  change lossOn G univ (fun x => decide (x∈U))+2*(∑ x∈U,(N G x\U).card)=2*86 at cut
  rw [va] at s; omega

private theorem isolated_forces_degree (o : Obs G) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {a b i : V} (da : G.degree a=9) (db : G.degree b=9) (di : G.degree i=9)
    (diff : N G a≠N G b) (ia : N G i≠N G a) (ib : N G i≠N G b)
    (ta : 2≤(C G a).card) (tb : 2≤(C G b).card)
    (missing : ¬(N G i∩K G a b).Nonempty) : ∀ x∈K G a b,G.degree x=8 := by
  classical
  let A := Repeated86.A G
  let N := Repeated86.N G
  let D := K G a b
  let C (v : V) := A.filter fun j => N j=N v
  let T := ((N a∪N b)∪(C a∪C b))ᶜ
  have empty : N i∩D=∅ := not_nonempty_iff_eq_empty.mp missing
  have iso : N i∩T=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro x hx
    obtain ⟨xi,xt⟩ := mem_inter.mp hx
    have hit : x∈N i∩D := mem_inter.mpr ⟨xi,mem_sdiff.mpr ⟨lows G o di xi,fun w => mem_compl.mp xt (mem_union_left _ w)⟩⟩
    rw [empty] at hit; simp at hit
  have close := isolated_high_overlaps G sat o.order o.mass o.cap o.six o.bad a b i da db di diff ia ib ta tb iso
  intro x hx
  show G.degree x=8
  have ni : x∉N i := fun h => missing ⟨x,mem_inter.mpr ⟨h,hx⟩⟩
  have nw := (mem_sdiff.mp hx).2
  have useRoot (v : V) (dv : G.degree v=9) (eight : m G i v=8) (nv : x∉N v) : G.degree x=8 := by
    have inc : x∈K G i v := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_union.mp h).elim ni nv⟩
    exact ((SixBlocks86.residual_counts G sat.prop o.order o.mass o.cap o.six o.bad i v di dv (.inr eight)).2.2.2.1 x inc).1
  rcases close with e|e
  · exact useRoot a da e.1 (fun z => nw (mem_union_left _ z))
  · exact useRoot b db e.1 (fun z => nw (mem_union_right _ z))

set_option maxHeartbeats 500000 in
/-- At five-point overlap every other high vertex has a neighbour among the
three low vertices outside the root neighbourhoods. -/
theorem five_overlap_hits_remainder (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let A := univ.filter fun j => G.degree j=9
    let N (j : V) := G.neighborFinset j
    let D := Aᶜ\(N a∪N b)
    ∀ i∈A,N i≠N a → N i≠N b → (N i∩D).Nonempty := by
  classical
  intro A N D i hi ia ib
  by_contra missing
  let o : Obs G := ⟨sat.prop,order,mass,cap,six,bad⟩
  have di := deg G hi
  have diff : N a≠N b := by intro e; change (N a∩N b).card=5 at five; rw [e,inter_self,show (N b).card=9 from ns G db] at five; omega
  let C (v : V) := A.filter fun j => N j=N v
  have empty : N i∩D=∅ := not_nonempty_iff_eq_empty.mp missing
  have dk := isolated_forces_degree G o sat da db di diff ia ib ta tb missing
  have count := degree_eight_budget G o D sdiff_subset dk
  have size := rem_size G o da db; change D.card+2=m G a b at size
  rw [show m G a b=5 from five] at size
  have d3 : D.card=3 := by omega
  let E := A\(C a∪C b)
  have e2 : E.card=2 := (other_cost G o da db diff ta tb).1
  obtain ⟨x,y,xy,es⟩ := card_eq_two.mp e2
  have off (j) (hj : j∈A) (out : j∉E) : (N j∩D).card=0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro k hk
    have h : j∈C a∪C b := by by_contra n; exact out (mem_sdiff.mpr ⟨hj,n⟩)
    have krow := (mem_inter.mp hk).1; have kout := (mem_sdiff.mp (mem_inter.mp hk).2).2
    rcases mem_union.mp h with h|h
    · exact kout (mem_union_left _ ((mem_filter.mp h).2 ▸ krow))
    · exact kout (mem_union_right _ ((mem_filter.mp h).2 ▸ krow))
  have reduce : (∑ j∈A,(N j∩D).card)=(N x∩D).card+(N y∩D).card := by
    rw [←sum_subset (show E⊆A from sdiff_subset) off,es]; simp [xy]
  change 8*D.card≤14+2*g G D+2*(∑ j∈A,(N j∩D).card) at count
  rw [reduce,d3] at count
  have lim := ((G.cliqueFree_induce_iff (D : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (D : Set V)=3 from (Fintype.card_coe D).trans d3] at lim
  change g G D≤2 at lim
  have small (v : V) : (N v∩D).card≤3 := (card_le_card inter_subset_right).trans d3.le
  have never (v : V) (eq : (N v∩D).card=3) : g G D=0 := by
    have all : N v∩D=D := eq_of_subset_of_card_le inter_subset_right (by omega)
    have sub : D⊆N v := fun k hk => (mem_inter.mp (all.ge hk)).1
    have ind : Independent G D := fun k hk l hl => neighbor_independent G sat.prop v k l (sub hk) (sub hl)
    have z := independent_zero G D ind
    have vol : (∑ k∈D,(mask G D k).card)=2*g G D := FiveHighParts.induced_volume G D
    omega
  have ie : i∈E := mem_sdiff.mpr ⟨hi,fun h => (mem_union.mp h).elim (fun ca => ia (mem_filter.mp ca).2) (fun cb => ib (mem_filter.mp cb).2)⟩
  rw [es] at ie; simp only [mem_insert,mem_singleton] at ie
  have zero : (N i∩D).card=0 := card_eq_zero.mpr empty
  rcases ie with eq|eq
  · rw [eq] at zero; have s := small y; have n := never y; by_cases full : (N y∩D).card=3
    · have no := n full; omega
    · omega
  · rw [eq] at zero; have s := small x; have n := never x; by_cases full : (N x∩D).card=3
    · have no := n full; omega
    · omega

/-- At four-point overlap, if neither residual low vertex has a high
neighbour, the two residual vertices are adjacent and their neighbourhoods
partition all sixteen low vertices into two independent sets of size eight. -/
theorem four_overlap_low_partition (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let A := univ.filter fun j => G.degree j=9
    let N (i : V) := G.neighborFinset i
    let D := Aᶜ\(N a∪N b)
    (∀ i∈A,N i∩D=∅) → ∃ x y,D={x,y} ∧ G.Adj x y ∧
      G.degree x=8 ∧ G.degree y=8 ∧ Disjoint (N x) (N y) ∧ N x∪N y=Aᶜ := by
  classical
  intro A N D off
  let o : Obs G := ⟨sat.prop,order,mass,cap,six,bad⟩
  have diff : N a≠N b := by intro e; change (N a∩N b).card=4 at four; rw [e,inter_self,show (N b).card=9 from ns G db] at four; omega
  let E := A\(C G a∪C G b)
  have e2 : E.card=2 := (other_cost G o da db diff ta tb).1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<E.card by omega)
  have hai := (mem_sdiff.mp hi).1
  have noa : N i≠N a := fun v => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨hai,v⟩))
  have nob : N i≠N b := fun v => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨hai,v⟩))
  have dk := isolated_forces_degree G o sat da db (deg G hai) diff noa nob ta tb (not_nonempty_iff_eq_empty.mpr (off i hai))
  have budget := degree_eight_budget G o D sdiff_subset dk
  change 8*D.card≤14+2*g G D+2*(∑ i∈A,(N i∩D).card) at budget
  rw [sum_eq_zero (fun j hj => card_eq_zero.mpr (off j hj))] at budget
  have sz := rem_size G o da db
  change D.card+2=m G a b at sz; rw [show m G a b=4 from four] at sz
  obtain ⟨x,y,ne,set⟩ := card_eq_two.mp (show D.card=2 by omega)
  have hx : x∈D := set ▸ by simp
  have hy : y∈D := set ▸ by simp
  have edge : G.Adj x y := by
    by_contra no
    have ind : Independent G D := by
      intro j hj k hk; rw [set] at hj hk; simp only [mem_insert,mem_singleton] at hj hk
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
      · exact G.loopless.irrefl _
      · exact no
      · exact fun e => no e.symm
      · exact G.loopless.irrefl _
    have vol : (∑ k∈D,(mask G D k).card)=2*g G D := FiveHighParts.induced_volume G D
    have z := independent_zero G D ind; omega
  have dis : Disjoint (N x) (N y) := Finset.disjoint_left.mpr fun j v w =>
    neighbor_independent G sat.prop j x y ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp v).symm)
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp w).symm) edge
  have inc (k) (hk : k∈D) : N k⊆Aᶜ := by
    intro j jk; apply mem_compl.mpr; intro hj
    have kj : k∈N j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jk).symm
    have h : k∈N j∩D := mem_inter.mpr ⟨kj,hk⟩
    rw [off j hj] at h; simp at h
  refine ⟨x,y,set,edge,dk x hx,dk y hy,dis,eq_of_subset_of_card_le (union_subset (inc x hx) (inc y hy)) ?_⟩
  rw [card_compl,order,show A.card=6 from six,card_union_of_disjoint dis]
  change 22-6≤(G.neighborFinset x).card+(G.neighborFinset y).card
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dk x hx,dk y hy]

#print axioms repeated_root_budget
#print axioms overlap_three_cut
#print axioms repeated_pair_four_or_five
#print axioms maximal_pair_rows
#print axioms isolated_high_overlaps
#print axioms five_overlap_hits_remainder
#print axioms four_overlap_low_partition
end Erdos23AdjacentNine.Repeated86
