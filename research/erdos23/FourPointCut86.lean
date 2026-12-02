import FourOverlapThree86

/-! Excluding a four-point intersection of two degree-nine neighbourhoods at 86 edges. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.FourPointCut86
open private Independent mask mask_add mask_disjoint neighbor_independent volume_peel
  volume_union independent_zero FiveHighParts.missing_cross from AdjacentNine
open private FourLow86.root_budget from FourLow86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An outside vertex not adjacent to either root sees at least three neighbours of
each root, except that the other root itself is excluded from the pair switch. -/
private theorem pair_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (ov : (G.neighborFinset b ∩ G.neighborFinset a).card=4)
    (z : V) (oz : z∉G.neighborFinset a) (nz : ¬G.Adj b z) (ne : b≠z) :
    3≤(mask G (G.neighborFinset a) z).card := by
  classical
  let S := G.neighborFinset a
  let d := ∑ v∈Sᶜ, (8-G.degree v)
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ob : b∈Sᶜ := mem_compl.mpr fun hb => ia a (by simp [da]) b (by simp [db])
    ((G.mem_neighborFinset _ _).mp hb)
  have ins : Independent G {b,z} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact G.loopless.irrefl _
    · exact nz
    · exact fun e => nz e.symm
    · exact G.loopless.irrefl _
  have h := (FourLow86.root_budget G sat order mass cap four bad a da).2 {b,z}
    (insert_subset ob (singleton_subset_iff.mpr (mem_compl.mpr oz))) ins
  simp only [sum_pair ne,db,ov] at h
  change 9+G.degree z+d≤4+2*(4+(mask G S z).card) at h
  have defZ : 8-G.degree z≤d := single_le_sum (f:=fun v => 8-G.degree v) (fun _ _ => Nat.zero_le _) (mem_compl.mpr oz)
  change 3≤(mask G S z).card
  omega

/-- Two disjoint rectangles blocked by the ends of an edge, together with the
residual degrees and deficits of the ends, cannot fit in this budget. -/
private theorem edge_arithmetic {f g p q r t u v : ℕ}
    (common : f+g≤4) (left : p+r≤5) (right : q+t≤5)
    (fp : 3≤f+p) (fq : 3≤f+q) (gr : 3≤g+r) (gt : 3≤g+t)
    (dx : 8≤f+p+q+u) (dy : 8≤g+r+t+v) (budget : p*q+r*t+u+v≤8) : False := by
  have one {a b : ℕ} (ha : 1≤a) (hb : 1≤b) : a+b≤a*b+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have two {a b : ℕ} (ha : 2≤a) (hb : 2≤b) : a+b≤a*b := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  have emptySide (f g p q r t u v : ℕ) (common : f+g≤4) (left : p+r≤5) (right : q+t≤5)
      (fp : 3≤f+p) (fq : 3≤f+q) (gr : 3≤g+r) (gt : 3≤g+t)
      (dx : 8≤f+p+q+u) (dy : 8≤g+r+t+v) (budget : p*q+r*t+u+v≤8)
      (zero : r=0 ∨ t=0) : False := by
    have g3 : 3≤g := by omega
    have h := two (show 2≤p by omega) (show 2≤q by omega)
    have pf : 0<f := by by_contra! nf; have := Nat.mul_le_mul (show 3≤p by omega) (show 3≤q by omega); omega
    rcases zero with z|z <;> omega
  by_cases e : r=0 ∨ t=0
  · exact emptySide f g p q r t u v common left right fp fq gr gt dx dy budget e
  by_cases h : p=0 ∨ q=0
  · exact emptySide g f r t p q v u (by omega) (by omega) (by omega) gr gt fp fq dy dx (by omega) h
  have := one (show 1≤p by omega) (show 1≤q by omega)
  have := one (show 1≤r by omega) (show 1≤t by omega)
  omega

/-- Two degree-nine vertices with exactly four common neighbours suffice for
a cut losing at most seventeen undirected edges. -/
theorem overlap_four_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (overlap : (G.neighborFinset a ∩ G.neighborFinset b).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let Z := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
  let S := G.neighborFinset a
  let R := G.neighborFinset b
  let F := S∩R
  let P := S\R
  let Q := R\S
  let W := S∪R
  let n (U : Finset V) (z : V) := (mask G U z).card
  let e := ∑ q∈Q,n P q
  let δ (z : V) := 8-G.degree z
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans db
  change F.card=4 at overlap
  have rev : (R∩S).card=4 := by rw [inter_comm]; exact overlap
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  have p5 : P.card=5 := by have h := card_union_of_disjoint cs; rw [splitS,s9,overlap] at h; omega
  have q5 : Q.card=5 := by have h := card_union_of_disjoint cr; rw [splitR,r9,overlap] at h; omega
  have z8 : Z.card=8 := by
    have h := card_union_of_disjoint cw
    rw [splitW,s9,q5] at h
    change Wᶜ.card=8
    rw [card_compl,h,order]
  have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have isR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have isQ : Independent G Q := fun x hx y hy => isR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have ns (z) : n S z=n F z+n P z := splitS ▸ mask_add G z F P cs
  have nr (z) : n R z=n F z+n Q z := splitR ▸ mask_add G z F Q cr
  -- At most four vertices of Z can exceed degree eight.
  have wZ : (∑ z∈Z,G.degree z)+(∑ z∈Z,δ z)≤68 := by
    have lim := sum_le_sum (s:=Z) fun z _ => show G.degree z+δ z≤8+(if G.degree z=9 then 1 else 0) by
      have bound := cap z; dsimp [δ]; split <;> omega
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,z8,sum_boole,Nat.cast_id] at lim
    have sub : Z.filter (fun z => G.degree z=9)⊆univ.filter (fun z => G.degree z=9) :=
      filter_subset_filter _ (subset_univ _)
    have size := card_le_card sub
    omega
  have dense : 36+(∑ z∈Z,n Z z)+2*(∑ z∈Z,δ z)≤2*e := by
    have eq (q) (hq : q∈Q) : n S q=n P q := by
      have zero : mask G F q=∅ := eq_empty_iff_forall_notMem.mpr fun f hf =>
        isR q (mem_sdiff.mp hq).1 f (mem_inter.mp (mem_inter.mp hf).2).2
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hf).1)
      have nul : n F q=0 := by simp [n,zero]
      have := ns q; omega
    have w := volume_union G S Q cw
    rw [splitW,independent_zero G S isS,independent_zero G Q isQ] at w
    change (∑ z∈W,n W z)=0+0+2*(∑ q∈Q,n S q) at w
    rw [sum_congr rfl eq] at w
    change _=0+0+2*e at w
    have v := volume_peel G W Z disjoint_compl_right
    rw [show W∪Z=univ from union_compl W] at v
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at v
    change 2*86+(∑ z∈Z,n Z z)=(∑ z∈W,n W z)+2*(∑ z∈Z,G.degree z) at v
    omega
  have inZ (z) (hz : z∈Z) : z∉S ∧ z∉R := by
    simpa only [Z,W,mem_compl,mem_union,not_or] using hz

  have ia := (obstruction_profile G sat.prop order cap bad).1
  have dsBound (a b : V) (da : G.degree a=9) (db : G.degree b=9)
      (ov : (G.neighborFinset b∩G.neighborFinset a).card=4) :
      (∑ z∈(G.neighborFinset a)ᶜ,δ z)≤3 := by
    have out : b∈(G.neighborFinset a)ᶜ := mem_compl.mpr fun hb =>
      ia a (by simp [da]) b (by simp [db]) ((G.mem_neighborFinset _ _).mp hb)
    have sw := (FourLow86.root_budget G sat order mass cap four bad a da).2 {b}
      (singleton_subset_iff.mpr out) (fun i hi j hj => by
        rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _)
    simp only [sum_singleton,db,ov] at sw
    dsimp [δ]
    omega
  have edge : ∃ x∈Z,∃ y∈Z,G.Adj x y := by
    by_contra! independentZ
    have touch (f) (hf : f∈F) : Z⊆G.neighborFinset f := by
      intro z hz
      apply (G.mem_neighborFinset _ _).mpr
      have ne : f≠z := fun eq => (inZ z hz).1 (eq ▸ (mem_inter.mp hf).1)
      by_contra no
      obtain ⟨C,iz,if',cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
      have one : C.card=1 := by have size := cx.2; rw [card_insert_of_notMem iz] at size; omega
      obtain ⟨t,rfl⟩ := card_eq_one.mp one
      have ft : G.Adj f t := cx.1 (by simp) (by simp) (by simpa using iz)
      have zt : G.Adj z t := cy.1 (by simp) (by simp) (by simpa using if')
      have ot : t∈Z := mem_compl.mpr fun h => (mem_union.mp h).elim
        (fun hs => isS f (mem_inter.mp hf).1 t hs ft) (fun hr => isR f (mem_inter.mp hf).2 t hr ft)
      exact independentZ z hz t ot zt
    have degF (f) (hf : f∈F) : 8≤G.degree f := by
      have h := card_le_card (touch f hf); rwa [z8,G.card_neighborFinset_eq_degree] at h

    have dS := dsBound a b da db rev
    have dR := dsBound b a db da overlap
    change (∑ z∈Sᶜ,δ z)≤3 at dS
    change (∑ z∈Rᶜ,δ z)≤3 at dR
    have weight := (FourLow86.root_budget G sat order mass cap four bad a da).1
    change (∑ z∈S,G.degree z)=64+(∑ z∈Sᶜ,δ z) at weight
    have df := sum_le_sum (s:=F) degF
    simp only [sum_const,Nat.nsmul_eq_mul,overlap] at df
    have dp := sum_le_sum_of_subset (f:=δ) (show P⊆Rᶜ from fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
    have floor := sum_le_sum (s:=P) fun z _ => show 8≤G.degree z+δ z by dsimp [δ]; omega
    simp only [sum_const,Nat.nsmul_eq_mul,p5,sum_add_distrib] at floor
    have split := sum_union (f:=fun z => G.degree z) cs
    rw [splitS] at split
    omega
  have side (t u : V) (tz : t∈Z) (uz : u∈Z) (tu : G.Adj t u) :
      3≤n F t+n P t ∧ 3≤n F t+n Q t := by
    have at' : a≠t := by rintro rfl; exact (inZ u uz).1 ((G.mem_neighborFinset _ _).mpr tu)
    have bt : b≠t := by rintro rfl; exact (inZ u uz).2 ((G.mem_neighborFinset _ _).mpr tu)
    rw [← ns,← nr]
    exact ⟨pair_bound G sat order mass cap four bad a b da db rev t (inZ t tz).1
      (fun h => (inZ t tz).2 ((G.mem_neighborFinset _ _).mpr h)) bt,
      pair_bound G sat order mass cap four bad b a db da overlap t (inZ t tz).2
      (fun h => (inZ t tz).1 ((G.mem_neighborFinset _ _).mpr h)) at'⟩
  have vol (i j) (ij : G.Adj i j) (jz : j∈Z) : 1≤n Z i :=
    card_pos.mpr ⟨j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jz⟩⟩
  have apartRows (U : Finset V) {i j : V} (ij : G.Adj i j) : n U i+n U j≤U.card := by
    have h := card_le_card (show mask G U i ∪ mask G U j ⊆ U from
      union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop U ij)] at h
  have degPart (i : V) : G.degree i=n F i+n P i+n Q i+n Z i := by
    have h := mask_add G i W Z disjoint_compl_right
    rw [show W∪Z=univ from union_compl W] at h
    have whole : (mask G univ i).card=G.degree i := by simp [mask]
    rw [whole] at h
    change G.degree i=n W i+n Z i at h
    have cross : n W i=n S i+n Q i := splitW ▸ mask_add G i S Q cw
    rw [cross,ns] at h; exact h
  obtain ⟨x,hx,y,hy,xy⟩ := edge
  have ⟨xp,xq⟩ := side x y hx hy xy
  have ⟨yp,yq⟩ := side y x hy hx xy.symm
  have partX := degPart x
  have partY := degPart y
  have minX : 8≤G.degree x+δ x := by dsimp [δ]; omega
  have minY : 8≤G.degree y+δ y := by dsimp [δ]; omega
  have cc := apartRows F xy
  have pp := apartRows P xy
  have qq := apartRows Q xy
  have sub : ({x,y}:Finset V)⊆Z := insert_subset hx (singleton_subset_iff.mpr hy)
  have cost := sum_le_sum_of_subset (f:=δ) sub
  rw [sum_pair xy.ne] at cost
  -- The two ends account for disjoint neighbour sets. Every member other
  -- than the ends contributes at least one further unit of residual degree.
  let U := mask G Z x ∪ mask G Z y
  let E : Finset V := {x,y}
  have cover : U⊆Z := union_subset inter_subset_right inter_subset_right
  have ins : E⊆U := insert_subset (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,hx⟩))
    (singleton_subset_iff.mpr (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩)))
  have ucard : U.card=n Z x+n Z y := card_union_of_disjoint (mask_disjoint G sat.prop Z xy)
  have floor (z) (hz : z∈U \ E) : 1≤n Z z := by
    rcases mem_union.mp (mem_sdiff.mp hz).1 with h|h
    · exact vol z x ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm hx
    · exact vol z y ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm hy
  have usum := sum_le_sum_of_subset (f:=n Z) cover
  have rest := sum_le_sum (s:=U \ E) floor
  have esize : E.card=2 := card_pair xy.ne
  have sz := card_sdiff_add_card_eq_card ins
  have esum : (∑ z∈E,n Z z)=n Z x+n Z y := sum_pair xy.ne
  have split := sum_sdiff ins (f:=n Z)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at rest
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have holes := (FiveHighParts.missing_cross G B sat.prop x).2 y xy
  change e+n P x*n Q x+n P y*n Q y≤P.card*Q.card at holes
  rw [p5,q5] at holes
  exact edge_arithmetic (by simpa only [overlap] using cc) (by simpa only [p5] using pp)
    (by simpa only [q5] using qq) xp xq yp yq
    (by omega : 8≤n F x+n P x+n Q x+(n Z x+δ x))
    (by omega : 8≤n F y+n P y+n Q y+(n Z y+δ y)) (by omega)

#print axioms overlap_four_cut

/-- Under failure of the target cut, all distinct high neighbourhoods meet in
exactly five vertices. -/
theorem high_intersection_five (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (different : G.neighborFinset a≠G.neighborFinset b) :
    (G.neighborFinset a∩G.neighborFinset b).card=5 := by
  rcases FourOverlapThree86.four_or_five G sat order mass cap four bad a b da db different with h|h
  · exact (bad (overlap_four_cut G sat order mass cap four a b da db h)).elim
  · exact h

#print axioms high_intersection_five

end Erdos23AdjacentNine.FourPointCut86
