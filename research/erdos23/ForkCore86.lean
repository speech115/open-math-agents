import FourEdgeCore86

/-! In the four-high case at 86 edges, a four-edge core must be a star. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ForkCore86
open private Independent mono mask mask_add mask_disjoint neighbor_independent volume_peel
  independent_zero FiveHighParts.induced_volume FiveHighParts.missing_cross from AdjacentNine
open private opposite from FourEdgeCore86
open private outside_counts common_of_nonedge from FivePoint86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If the only possible monochromatic edge is uw, its two orientations
contribute at most two to the ordered loss. -/
private theorem one_edge_loss (T : Finset V) (c : V → Bool) (u w : V)
    (onlyPair : ∀ x∈T,∀ y∈T,G.Adj x y → c x=c y →
      (x=u ∧ y=w) ∨ (x=w ∧ y=u)) : lossOn G T c≤2 := by
  classical
  let mark (a b x y : V) : ℕ := if x=a then (if y=b then 1 else 0) else 0
  have count (a b : V) : (∑ x,∑ y,mark a b x y)=1 := by rw [sum_comm]; simp [mark]
  have row (x) (hx : x∈T) (y) (hy : y∈T) :
      mono G c x y≤mark u w x y+mark w u x y := by
    by_cases h : G.Adj x y ∧ c x=c y
    · rcases onlyPair x hx y hy h.1 h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mono,h,mark]
    · simp [mono,h]
  calc
    lossOn G T c ≤ ∑ x∈T,∑ y∈T,(mark u w x y+mark w u x y) :=
      sum_le_sum fun x hx => sum_le_sum (row x hx)
    _ ≤ ∑ x,∑ y,(mark u w x y+mark w u x y) :=
      (sum_le_sum fun x _ => sum_le_sum_of_subset (f:=fun y => mark u w x y+mark w u x y) (subset_univ T)).trans
        (sum_le_sum_of_subset (subset_univ T))
    _ = 2 := by simp only [sum_add_distrib,count]

/-- In the subdivided star, every vertex lies on an edge whose two internal
degrees sum to at most four. Only the 3--2 edge can violate that bound. -/
private theorem fork_edges (K : Finset V) (five : K.card=5) (u v : V)
    (uk : u∈K) (vk : v∈K) (vu : v≠u) (uv : ¬G.Adj u v)
    (du : (mask G K u).card=3) (dv : (mask G K v).card=1)
    (cover : ∀ x∈K,∀ y∈K,G.Adj x y → x=u ∨ x=v ∨ y=u ∨ y=v) :
    ∃ w∈K, (∀ x∈K,∃ y∈K,G.Adj x y ∧ (mask G K x).card+(mask G K y).card≤4) ∧
      ∀ x∈K,∀ y∈K,G.Adj x y → (mask G K x).card+(mask G K y).card≤4 ∨
        (x=u ∧ y=w) ∨ (x=w ∧ y=u) := by
  classical
  obtain ⟨w,eq⟩ := card_eq_one.mp dv
  have win : w∈mask G K v := by rw [eq]; simp
  obtain ⟨avw,wk⟩ := mem_inter.mp win
  have vw := (G.mem_neighborFinset v w).mp avw
  have wv := vw.ne.symm
  have wu : w≠u := fun h => uv (h ▸ vw.symm)
  have onlyV {x} (xk : x∈K) (vx : G.Adj v x) : x=w := by
    have hm : x∈mask G K v := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vx,xk⟩
    simpa only [eq,mem_singleton] using hm
  have sub : mask G K u⊆(K.erase u).erase v := fun x hx => by
    obtain ⟨ax,xk⟩ := mem_inter.mp hx
    have ux := (G.mem_neighborFinset u x).mp ax
    exact mem_erase.mpr ⟨fun h => uv (h ▸ ux),mem_erase.mpr ⟨ux.ne.symm,xk⟩⟩
  have allU : mask G K u=(K.erase u).erase v := by
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨vu,vk⟩),card_erase_of_mem uk,five,du]
  have seesU {x} (xk : x∈K) (xu : x≠u) (xv : x≠v) : G.Adj u x := by
    have hx : x∈mask G K u := allU ▸ mem_erase.mpr ⟨xv,mem_erase.mpr ⟨xu,xk⟩⟩
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have two {x} (xk : x∈K) (xu : x≠u) (xv : x≠v) : (mask G K x).card≤2 := by
    have incl : mask G K x⊆{u,v} := fun y hy => by
      have h := cover x xk y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      simpa only [mem_insert,mem_singleton] using (h.resolve_left xu).resolve_left xv
    simpa [vu.symm] using card_le_card incl
  have leaf {x} (xk : x∈K) (xu : x≠u) (xv : x≠v) (xw : x≠w) : (mask G K x).card≤1 := by
    have incl : mask G K x⊆{u} := fun y hy => by
      have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
      rcases ((cover x xk y (mem_inter.mp hy).2 xy).resolve_left xu).resolve_left xv with h|rfl
      · exact mem_singleton.mpr h
      · exact (xw (onlyV xk xy.symm)).elim
    simpa using card_le_card incl
  have other : ∃ x∈mask G K u,x≠w := by
    by_contra! h
    have sub : mask G K u⊆{w} := fun x hx => mem_singleton.mpr (h x hx)
    have bound := card_le_card sub; rw [du,card_singleton] at bound; omega
  obtain ⟨l,hl,lw⟩ := other
  have ul := (G.mem_neighborFinset _ _).mp (mem_inter.mp hl).1
  have lk := (mem_inter.mp hl).2
  have dl := leaf lk ul.ne.symm (fun h => uv (h ▸ ul)) lw
  have dw := two wk wu wv
  refine ⟨w,wk,?_,?_⟩
  · intro x xk
    by_cases xu : x=u
    · subst x; exact ⟨l,lk,ul,by omega⟩
    by_cases xv : x=v
    · subst x; exact ⟨w,wk,vw,by omega⟩
    by_cases xw : x=w
    · subst x; exact ⟨v,vk,vw.symm,by omega⟩
    have dx := leaf xk xu xv xw
    exact ⟨u,uk,(seesU xk xu xv).symm,by omega⟩
  · have atU (y) (yk : y∈K) (uy : G.Adj u y) : (mask G K u).card+(mask G K y).card≤4 ∨ y=w := by
      by_cases yw : y=w
      · exact Or.inr yw
      have dy := leaf yk uy.ne.symm (fun h => uv (h ▸ uy)) yw
      exact Or.inl (by omega)
    intro x xk y yk xy
    rcases cover x xk y yk xy with rfl|rfl|rfl|rfl
    · rcases atU y yk xy with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl,h⟩)
    · have eqw := onlyV yk xy; subst y; exact Or.inl (by omega)
    · rcases atU x xk xy.symm with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨h,rfl⟩)
    · have eqw := onlyV xk xy.symm; subst x; exact Or.inl (by omega)

set_option maxHeartbeats 1400000 in
private theorem four_edge_data (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    let F := S∩R
    let P := S \ R
    let Q := R \ S
    let Z := (S∪R)ᶜ
    let n (U : Finset V) (x : V) := (mask G U x).card
    let M := 16-(∑ q∈Q,n P q)
    let D := ∑ z∈K,(8-G.degree z)
    t=4 →
    (∀ x∈A,G.neighborFinset x=S ∨ G.neighborFinset x=R) ∧
    (∀ x∈A,G.neighborFinset x⊆S∪R) ∧ Disjoint S Q ∧
    Independent G S ∧ Independent G Q ∧ (∀ f∈F,G.neighborFinset f⊆Z) ∧
    K.card=5 ∧ K∪A=Z ∧ Disjoint K A ∧ P.card=4 ∧ Q.card=4 ∧
    D+M≤2 ∧ (∀ {x y},G.Adj x y → n P x*n Q x+n P y*n Q y≤M) ∧
    (∀ U : Finset V,∀ {x y},G.Adj x y → n U x+n U y≤U.card) ∧
    (∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x) ∧
    (∀ x,n S x=n F x+n P x) ∧ (∀ x,n R x=n F x+n Q x) := by
  classical
  intro A S R K t F P Q Z n M D edges
  let W := S∪R
  let δ (z : V) := 8-G.degree z
  let e := ∑ q∈Q,(G.neighborFinset q∩P).card
  change A.card=4 at four
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have az : A⊆Z := fun x hx => mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun hs => ia a ha x hx ((G.mem_neighborFinset _ _).mp hs))
    (fun hr => ia b hb x hx ((G.mem_neighborFinset _ _).mp hr))
  have types (x) (hx : x∈A) : G.neighborFinset x=S ∨ G.neighborFinset x=R :=
    FivePoint86.two_types_at_pair G sat order mass cap four bad a b da db five x (mem_filter.mp hx).2
  have highIn (x) (hx : x∈A) : G.neighborFinset x⊆W := by
    rcases types x hx with eq|eq
    · rw [eq]; exact subset_union_left
    · rw [eq]; exact subset_union_right
  have noHigh {z h} (zk : z∈K) (ha : h∈A) : ¬G.Adj z h := fun adj =>
    mem_compl.mp (mem_sdiff.mp zk).1 (highIn h ha ((G.mem_neighborFinset _ _).mpr adj.symm))
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans db
  have cs : Disjoint F P := disjoint_left.mpr fun _ hf hp => (mem_sdiff.mp hp).2 (mem_inter.mp hf).2
  have cr : Disjoint F Q := disjoint_left.mpr fun _ hf hq => (mem_sdiff.mp hq).2 (mem_inter.mp hf).1
  have cw : Disjoint S Q := disjoint_left.mpr fun _ hs hq => (mem_sdiff.mp hq).2 hs
  have splitS : F∪P=S := by ext; simp only [F,P,mem_union,mem_inter,mem_sdiff]; tauto
  have splitR : F∪Q=R := by ext; simp only [F,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have splitW : S∪Q=W := by ext; simp only [W,Q,mem_union,mem_sdiff]; tauto
  change F.card=5 at five
  have p4 : P.card=4 := by have h := card_union_of_disjoint cs; rw [splitS,s9,five] at h; omega
  have q4 : Q.card=4 := by have h := card_union_of_disjoint cr; rw [splitR,r9,five] at h; omega
  have z9 : Z.card=9 := by
    have h := card_union_of_disjoint cw
    rw [splitW,s9,q4] at h
    change Wᶜ.card=9
    rw [card_compl,h,order]
  have k5 : K.card=5 := by change (Z \ A).card=5; rw [card_sdiff_of_subset az,z9,four]
  have splitZ : K∪A=Z := by rw [union_comm]; exact union_sdiff_of_subset az
  have ka : Disjoint K A := disjoint_left.mpr fun _ ik => (mem_sdiff.mp ik).2
  have isS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have isR : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have isQ : Independent G Q := fun x hx y hy => isR x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have fOutside {f} (hf : f∈F) : G.neighborFinset f⊆Z := fun x hx => mem_compl.mpr fun h =>
    (mem_union.mp h).elim (fun hs => isS f (mem_inter.mp hf).1 x hs ((G.mem_neighborFinset _ _).mp hx))
      (fun hr => isR f (mem_inter.mp hf).2 x hr ((G.mem_neighborFinset _ _).mp hx))

  have core := FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five
  have balance : t+(∑ z∈K,δ z)+(16-e)=6 := core.2.2.1
  have budget : D+M≤2 := by change t+D+M=6 at balance; omega
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have bothRect {x y : V} (xy : G.Adj x y) : n P x*n Q x+n P y*n Q y≤M := by
    have h := (FiveHighParts.missing_cross G B sat.prop x).2 y xy
    change e+n P x*n Q x+n P y*n Q y≤P.card*Q.card at h
    rw [p4,q4] at h; change _≤16-e; omega
  have apart (U : Finset V) {x y : V} (xy : G.Adj x y) : n U x+n U y≤U.card := by
    have h := card_le_card (show mask G U x∪mask G U y⊆U from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop U xy)] at h
  have part (x) (xk : x∈K) : G.degree x=n F x+n P x+n Q x+n K x := by
    have ns : n S x=n F x+n P x := splitS ▸ mask_add G x F P cs
    have nw : n W x=n S x+n Q x := splitW ▸ mask_add G x S Q cw
    have nz : n Z x=n K x+n A x := splitZ ▸ mask_add G x K A ka
    have za : n A x=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun h hh =>
      noHigh xk (mem_inter.mp hh).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hh).1))
    have whole := mask_add G x W Z disjoint_compl_right
    rw [show W∪Z=univ from union_compl W] at whole
    have total : (mask G univ x).card=G.degree x := by simp [mask]
    rw [total] at whole
    change G.degree x=n W x+n Z x at whole
    omega
  exact ⟨types,highIn,cw,isS,isQ,fun _ hf => fOutside hf,k5,splitZ,ka,p4,q4,budget,
    fun h => bothRect h,fun U _ _ h => apart U h,part,
    fun x => splitS ▸ mask_add G x F P cs,fun x => splitR ▸ mask_add G x F Q cr⟩

set_option maxHeartbeats 2400000 in
/-- A four-edge core with no vertex adjacent to all four others forces the target cut. -/
theorem nonstar_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=4 → (∀ x∈K,(G.neighborFinset x∩K).card≤3) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A S R K t edges low
  by_contra bad
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let e := ∑ q∈Q,(G.neighborFinset q∩P).card
  let W := S∪R
  let Z := Wᶜ
  let n (U : Finset V) (z : V) := (mask G U z).card
  let δ (z : V) := 8-G.degree z
  let D := ∑ z∈K,δ z
  let M := 16-e
  change A.card=4 at four
  change F.card=5 at five
  obtain ⟨types,highIn,cw,isS,isQ,fOutside,k5,splitZ,ka,p4,q4,budget,bothRect,apart,part,_⟩ :=
    four_edge_data G sat order mass cap four bad a b da db five edges
  change D+M≤2 at budget
  change ∀ {x y : V},G.Adj x y → n P x*n Q x+n P y*n Q y≤M at bothRect
  change ∀ U : Finset V,∀ {x y : V},G.Adj x y → n U x+n U y≤U.card at apart
  change ∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x at part
  change K.card=5 at k5
  change P.card=4 at p4
  change Q.card=4 at q4
  change K∪A=Z at splitZ
  have floor (x) : 8≤G.degree x+δ x := by dsimp [δ]; omega
  have along {x y : V} (xk : x∈K) (yk : y∈K) (xy : G.Adj x y) (thin : n K x+n K y≤4) :
      (0<n P x ∧ n Q x=0 ∧ n P y=0 ∧ 0<n Q y) ∨ (n P x=0 ∧ 0<n Q x ∧ 0<n P y ∧ n Q y=0) := by
    have f := apart F xy
    have dx := part x xk; have dy := part y yk
    have cost := sum_le_sum_of_subset (f:=δ) (show ({x,y}:Finset V)⊆K from insert_subset xk (singleton_subset_iff.mpr yk))
    rw [sum_pair xy.ne] at cost
    change δ x+δ y≤D at cost
    have fx := floor x; have fy := floor y
    exact opposite (by simpa only [p4] using apart P xy) (by simpa only [q4] using apart Q xy)
      (by omega) (bothRect xy) budget


  obtain ⟨u,uk,ustar|⟨du,v,vk,vu,uv,dv,cover⟩⟩ :=
    FourEdgeCore86.branch_at_four G sat order mass cap four bad a b da db five edges
  · have bound := low u uk; change (G.neighborFinset u∩K).card=4 at ustar; omega
  obtain ⟨w,_wk,every,exceptions⟩ := fork_edges G K k5 u v uk vk vu uv du dv cover
  have oneSide (x) (xz : x∈Z) : n P x=0 ∨ n Q x=0 := by
    by_cases h : x∈A
    · rcases types x h with eq|eq
      · right; change (G.neighborFinset x∩Q).card=0; rw [eq,disjoint_iff_inter_eq_empty.mp cw,card_empty]
      · left; change (G.neighborFinset x∩P).card=0
        have dis : Disjoint R P := disjoint_left.mpr fun z hz hp => (mem_sdiff.mp hp).2 hz
        rw [eq,disjoint_iff_inter_eq_empty.mp dis,card_empty]
    have xk : x∈K := mem_sdiff.mpr ⟨xz,h⟩
    obtain ⟨y,yk,xy,thin⟩ := every x xk
    rcases along xk yk xy thin with h|h
    · exact Or.inr h.2.1
    · exact Or.inl h.1
  -- Colour P and Q oppositely. Each outside vertex takes the colour opposite
  -- its exclusive neighbours, with the single possible exception recorded below.
  let c (x : V) := decide (x∈P ∨ (x∈Z ∧ n P x=0))
  have blocks {x} (hx : x∈Fᶜ) : x∈P ∨ x∈Q ∨ x∈Z := by
    change x∈S \ R ∨ x∈R \ S ∨ x∈(S∪R)ᶜ
    change x∈(S∩R)ᶜ at hx
    simp only [mem_sdiff,mem_compl,mem_inter,mem_union] at hx ⊢; tauto
  have zNotP {x} (xz : x∈Z) : x∉P := fun h => mem_compl.mp xz (mem_union_left R (mem_sdiff.mp h).1)
  have pColor {x} (xp : x∈P) : c x=true := by simp [c,xp]
  have qColor {x} (xq : x∈Q) : c x=false := by
    have xp : x∉P := fun h => (mem_sdiff.mp xq).2 (mem_sdiff.mp h).1
    have xz : x∉Z := fun h => mem_compl.mp h (mem_union_right S (mem_sdiff.mp xq).1)
    simp [c,xp,xz]
  have zColor {x} (xz : x∈Z) : c x=decide (n P x=0) := by simp [c,zNotP xz,xz]
  have fromP {x y} (xp : x∈P) (yf : y∈Fᶜ) (xy : G.Adj x y) : c x≠c y := by
    rw [pColor xp]
    rcases blocks yf with yp|yq|yz
    · exact (isS x (mem_sdiff.mp xp).1 y (mem_sdiff.mp yp).1 xy).elim
    · simp [qColor yq]
    · have pos : 0<n P y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xp⟩⟩
      simp [zColor yz,pos.ne']
  have fromQ {x y} (xq : x∈Q) (yf : y∈Fᶜ) (xy : G.Adj x y) : c x≠c y := by
    rw [qColor xq]
    rcases blocks yf with yp|yq|yz
    · simp [pColor yp]
    · exact (isQ x xq y yq xy).elim
    · have pos : 0<n Q y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xq⟩⟩
      simp [zColor yz,(oneSide y yz).resolve_right pos.ne']

  have onlyPair (x) (xf : x∈Fᶜ) (y) (yf : y∈Fᶜ) (xy : G.Adj x y) (same : c x=c y) :
      (x=u ∧ y=w) ∨ (x=w ∧ y=u) := by
    rcases blocks xf with xp|xq|xz
    · exact (fromP xp yf xy same).elim
    · exact (fromQ xq yf xy same).elim
    rcases blocks yf with yp|yq|yz
    · exact (fromP yp xf xy.symm same.symm).elim
    · exact (fromQ yq xf xy.symm same.symm).elim
    have xk : x∈K := mem_sdiff.mpr ⟨xz,fun h => mem_compl.mp yz (highIn x h ((G.mem_neighborFinset _ _).mpr xy))⟩
    have yk : y∈K := mem_sdiff.mpr ⟨yz,fun h => mem_compl.mp xz (highIn y h ((G.mem_neighborFinset _ _).mpr xy.symm))⟩
    rcases exceptions x xk y yk xy with thin|pair
    · rw [zColor xz,zColor yz] at same
      rcases along xk yk xy thin with h|h
      · simp [h.1.ne',h.2.2.1] at same
      · simp [h.1,h.2.2.1.ne'] at same
    · exact pair
  have cost := one_edge_loss G Fᶜ c u w onlyPair
  -- Four independent neighbours in the five-set would cover all its edges
  -- by the single remaining vertex, which can cover at most three.
  have capF (f) (hf : f∈F) : G.degree f≤7 := by
    let I := mask G K f
    let C := K \ I
    have ik : I⊆K := inter_subset_right
    have ic : Disjoint I C := disjoint_left.mpr fun _ hi hc => (mem_sdiff.mp hc).2 hi
    have cover : I∪C=K := union_sdiff_of_subset ik
    have ind : Independent G I := fun x hx y hy => neighbor_independent G sat.prop f x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have floor := volume_peel G I C ic
    rw [cover,independent_zero G I ind] at floor
    have vol := FiveHighParts.induced_volume G K
    change (∑ z∈K,n K z)=2*t at vol
    change (∑ z∈K,n K z)+_=0+2*(∑ z∈C,n K z) at floor
    have bound := sum_le_sum (s:=C) (fun x hx => show n K x≤3 from low x (mem_sdiff.mp hx).1)
    simp only [sum_const,Nat.nsmul_eq_mul] at bound
    have sizes := card_union_of_disjoint ic
    rw [cover,k5] at sizes
    have three : I.card≤3 := by omega
    have eq : n Z f=G.degree f := by change (G.neighborFinset f∩Z).card=_; rw [inter_eq_left.mpr (fOutside f hf),G.card_neighborFinset_eq_degree]
    have partF : n Z f=n K f+n A f := splitZ ▸ mask_add G f K A ka
    have na : n A f≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset f) (s₂:=A))).trans_eq four
    change n K f≤3 at three
    omega
  obtain ⟨color,cut⟩ := extend_cut G Fᶜ F c disjoint_compl_left
  rw [union_comm,union_compl] at cut
  have bound := sum_le_sum (s:=F) (fun f hf => show 2*(G.degree f/2)≤6 by have := capF f hf; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,five] at bound
  exact bad ⟨color,by omega⟩

#print axioms nonstar_cut

/-- Every remaining four-edge core has a vertex adjacent to all other core vertices. -/
theorem star_at_four (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=4 → ∃ u∈K,(G.neighborFinset u∩K).card=4 := by
  classical
  intro A S R K t edges
  have k5 : K.card=5 := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).1
  by_contra! absent
  apply bad (nonstar_cut G sat order mass cap four a b da db five edges ?_)
  intro x xk
  change (G.neighborFinset x∩K).card≤3
  have sub : G.neighborFinset x∩K⊆K.erase x := fun y hy => mem_erase.mpr
    ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).ne.symm,(mem_inter.mp hy).2⟩
  have lim := card_le_card sub
  rw [card_erase_of_mem xk,k5] at lim
  have ne := absent x xk
  omega

#print axioms star_at_four

set_option maxHeartbeats 1800000 in
/-- At a star centre, one or two common neighbours see the centre and the
rest see all four leaves. Every leaf has neighbours on exactly one exclusive side. -/
theorem star_rows (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    let F := S∩R
    let P := S \ R
    let Q := R \ S
    t=4 → ∀ u∈K,(G.neighborFinset u∩K).card=4 →
      let C := G.neighborFinset u∩F
      1≤C.card ∧ C.card≤2 ∧
      (∀ f∈F,G.neighborFinset f∩K=if f∈C then {u} else K.erase u) ∧
      ∀ x∈K.erase u,G.neighborFinset x∩K={u} ∧ G.neighborFinset x∩F=F \ C ∧
        (((G.neighborFinset x∩P).Nonempty ∧ G.neighborFinset x∩Q=∅) ∨
         (G.neighborFinset x∩P=∅ ∧ (G.neighborFinset x∩Q).Nonempty)) := by
  classical
  intro A S R K t F P Q edges u uk du C
  let n (U : Finset V) (x : V) := (mask G U x).card
  let D := ∑ z∈K,(8-G.degree z)
  let M := 16-(∑ q∈Q,n P q)
  let Z := (S∪R)ᶜ
  obtain ⟨_,_,_,_,_,fOutside,k5,splitZ,_,_,_,budget,bothRect,_,part,srow,rrow⟩ :=
    four_edge_data G sat order mass cap four bad a b da db five edges
  change D+M≤2 at budget
  change ∀ {x y : V},G.Adj x y → n P x*n Q x+n P y*n Q y≤M at bothRect
  change ∀ x∈K,G.degree x=n F x+n P x+n Q x+n K x at part
  change K.card=5 at k5
  change F.card=5 at five
  change A.card=4 at four
  have uc : mask G K u=K.erase u := by
    apply eq_of_subset_of_card_le
    · intro x hx; exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).ne.symm,(mem_inter.mp hx).2⟩
    · rw [card_erase_of_mem uk,k5]; exact du.ge
  have sees {x} (xl : x∈K.erase u) : G.Adj u x :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (show x∈mask G K u from uc.symm ▸ xl)).1
  have leaf {x} (xl : x∈K.erase u) : mask G K x={u} := by
    apply Subset.antisymm
    · intro y hy
      by_contra! ne
      have yl : y∈K.erase u := mem_erase.mpr ⟨by simpa using ne,(mem_inter.mp hy).2⟩
      exact neighbor_independent G sat.prop u x y ((G.mem_neighborFinset _ _).mpr (sees xl))
        ((G.mem_neighborFinset _ _).mpr (sees yl)) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sees xl).symm,uk⟩)
  have maxRow := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).2.2.2.2
  have rows (f) (hf : f∈F) : G.neighborFinset f∩K=if f∈C then {u} else K.erase u := by
    by_cases h : f∈C
    · rw [if_pos h]
      have uf := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
      apply Subset.antisymm
      · intro x hx
        by_contra! ne
        have xl : x∈K.erase u := mem_erase.mpr ⟨by simpa using ne,(mem_inter.mp hx).2⟩
        exact neighbor_independent G sat.prop u f x ((G.mem_neighborFinset _ _).mpr uf)
          ((G.mem_neighborFinset _ _).mpr (sees xl)) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uf.symm,uk⟩)
    · rw [if_neg h]
      have fu : ¬G.Adj f u := fun adj => h (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,hf⟩)
      apply Subset.antisymm
      · intro x hx
        exact mem_erase.mpr ⟨fun eq => fu (eq ▸ (G.mem_neighborFinset f x).mp (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      · intro x xl
        have xk := (mem_erase.mp xl).2
        refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,xk⟩
        by_contra absent
        obtain ⟨w,wk,fw,xw⟩ := maxRow f hf x xk absent
        have hm : w∈mask G K x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,wk⟩
        rw [leaf xl,mem_singleton] at hm
        exact fu (hm ▸ fw)
  have leafF {x} (xl : x∈K.erase u) : G.neighborFinset x∩F=F \ C := by
    ext f
    have iff (hf : f∈F) : G.Adj x f ↔ f∉C := by
      have eq := rows f hf
      constructor
      · intro xf fc
        have hm : x∈G.neighborFinset f∩K := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xf.symm,(mem_erase.mp xl).2⟩
        rw [eq,if_pos fc,mem_singleton] at hm; exact (mem_erase.mp xl).1 hm
      · intro fc
        rw [if_neg fc] at eq
        exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show x∈G.neighborFinset f∩K from eq.symm ▸ xl)).1).symm
    simp only [mem_inter,mem_sdiff,mem_neighborFinset]
    by_cases hf : f∈F <;> simp [hf,iff]
  have oz : u∈Z := (mem_sdiff.mp uk).1
  have first : 1≤C.card := (FivePoint86.common_neighbours G sat order mass cap four bad a b da db five).1 u oz
  have last : C.card≤2 := by
    have total : (∑ z,(8-G.degree z))=8 := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1.trans (by rw [four])
    have per (f) (fc : f∈C) : 3≤8-G.degree f := by
      have hf : f∈F := (mem_inter.mp fc).2
      have sub : G.neighborFinset f⊆insert u A := fun x hx => by
        have xz := fOutside f hf hx
        rw [←splitZ] at xz
        rcases mem_union.mp xz with xk|xa
        · have hm := mem_inter.mpr ⟨hx,xk⟩
          rw [rows f hf,if_pos fc,mem_singleton] at hm
          exact mem_insert.mpr (Or.inl hm)
        · exact mem_insert_of_mem xa
      have h := (card_le_card sub).trans (card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree,four] at h
      omega
    have lower := sum_le_sum (s:=C) per
    simp only [sum_const,Nat.nsmul_eq_mul] at lower
    have upper := sum_le_sum_of_subset (f:=fun z => 8-G.degree z) (subset_univ C)
    omega
  refine ⟨first,last,rows,?_⟩
  intro x xl
  refine ⟨leaf xl,leafF xl,?_⟩
  have xk := (mem_erase.mp xl).2
  have deg := part x xk
  have nk : n K x=1 := by change (mask G K x).card=_; rw [leaf xl,card_singleton]
  have nf : n F x=5-C.card := by change (G.neighborFinset x∩F).card=_; rw [leafF xl,card_sdiff_of_subset inter_subset_right,five]
  have spent : 8-G.degree x≤D := single_le_sum (f:=fun i => 8-G.degree i) (fun _ _ => Nat.zero_le _) xk
  have prod := bothRect (sees xl)
  have positive : 0<n P x+n Q x := by omega
  have pure : n P x=0 ∨ n Q x=0 := by
    by_contra! h
    have pairCost : n P x+n Q x≤n P x*n Q x+1 := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show n P x≠0 by omega)
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n Q x≠0 by omega)
      rw [hi,hj,Nat.succ_mul,Nat.mul_succ]; omega
    have centerF : n F u=C.card := rfl
    have center (one : C.card=1) : 0<n P u*n Q u := by
      have os : u∈Sᶜ := mem_compl.mpr fun hs => mem_compl.mp oz (mem_union_left R hs)
      have or' : u∈Rᶜ := mem_compl.mpr fun hr => mem_compl.mp oz (mem_union_right S hr)
      have ls : 2≤n S u := (outside_counts G sat order mass cap four bad a da).1 u os
      have lr : 2≤n R u := (outside_counts G sat order mass cap four bad b db).1 u or'
      have ns : n S u=n F u+n P u := srow u
      have nr : n R u=n F u+n Q u := rrow u
      exact Nat.mul_pos (by omega) (by omega)
    by_cases one : C.card=1
    · have := center one; omega
    · omega
  rcases pure with left|right
  · exact Or.inr ⟨card_eq_zero.mp left,card_pos.mp (show 0<n Q x by omega)⟩
  · exact Or.inl ⟨card_pos.mp (show 0<n P x by omega),card_eq_zero.mp right⟩

#print axioms star_rows

/-- All missing pairs between the exclusive sides form exactly the rectangle
selected by the centre of the four-edge star. -/
theorem star_holes (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    let P := S \ R
    let Q := R \ S

    t=4 → ∀ u∈K,(G.neighborFinset u∩K).card=4 →
      (∀ p∈P,∀ q∈Q,G.Adj p q ↔ ¬(G.Adj u p ∧ G.Adj u q)) ∧
      16-(∑ q∈Q,(G.neighborFinset q∩P).card)=(G.neighborFinset u∩P).card*(G.neighborFinset u∩Q).card := by
  classical
  intro A S R K t P Q edges u uk du
  let U := G.neighborFinset u∩P
  let W := G.neighborFinset u∩Q
  have cross := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).2.2.2.1
  have leaves := (star_rows G sat order mass cap four bad a b da db five edges u uk du).2.2.2
  have rule (p) (hp : p∈P) (q) (hq : q∈Q) : G.Adj p q ↔ ¬(G.Adj u p ∧ G.Adj u q) := by
    rw [cross p hp q hq,Finset.disjoint_left]
    constructor
    · intro dis h
      exact dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1.symm,uk⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.2.symm,uk⟩)
    · intro no z zp zq
      have pz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zp).1
      have qz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zq).1
      by_cases zu : z=u
      · subst z; exact no ⟨pz.symm,qz.symm⟩
      have zl : z∈K.erase u := mem_erase.mpr ⟨zu,(mem_inter.mp zp).2⟩
      rcases (leaves z zl).2.2 with h|h
      · have hm : q∈G.neighborFinset z∩Q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qz.symm,hq⟩
        rw [h.2] at hm; exact notMem_empty q hm
      · have hm : p∈G.neighborFinset z∩P := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz.symm,hp⟩
        rw [h.1] at hm; exact notMem_empty p hm
  refine ⟨rule,?_⟩
  have iu : U⊆P := inter_subset_right
  have iw : W⊆Q := inter_subset_right
  have data := four_edge_data G sat order mass cap four bad a b da db five edges
  have p4 : P.card=4 := data.2.2.2.2.2.2.2.2.2.1
  have q4 : Q.card=4 := data.2.2.2.2.2.2.2.2.2.2.1
  have row (q) (hq : q∈Q) :
      (G.neighborFinset q∩P).card+(if q∈W then U.card else 0)=4 := by
    by_cases qw : q∈W
    · have uq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qw).1
      have eq : G.neighborFinset q∩P=P \ U := by
        ext p
        by_cases hp : p∈P
        · have iff := rule p hp q hq
          simp only [U,mem_inter,mem_sdiff,mem_neighborFinset,hp,and_true,true_and,G.adj_comm q p,iff,uq]
        · simp [hp]
      rw [eq,if_pos qw,card_sdiff_of_subset iu]
      exact (Nat.sub_add_cancel (card_le_card iu)).trans p4
    · have uq : ¬G.Adj u q := fun h => qw (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hq⟩)
      have eq : G.neighborFinset q∩P=P := inter_eq_right.mpr fun p hp => (G.mem_neighborFinset _ _).mpr
        (((rule p hp q hq).mpr (fun h => uq h.2)).symm)
      rw [eq,if_neg qw,add_zero,p4]
  have count := sum_congr (s₁:=Q) rfl row
  simp only [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr iw,sum_const,Nat.nsmul_eq_mul,q4] at count
  change 16-_ = U.card*W.card
  rw [Nat.mul_comm]
  omega

#print axioms star_holes

set_option maxHeartbeats 1000000 in
/-- A leaf sees an entire exclusive side minus the centre's neighbours
there. Thus its side, together with the centre's row, determines the leaf. -/
theorem star_leaf_neighbourhoods (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    let P := S \ R
    let Q := R \ S

    t=4 → ∀ u∈K,(G.neighborFinset u∩K).card=4 → ∀ x∈K.erase u,
      (G.neighborFinset x∩P=P \ (G.neighborFinset u∩P) ∧ G.neighborFinset x∩Q=∅) ∨
      (G.neighborFinset x∩Q=Q \ (G.neighborFinset u∩Q) ∧ G.neighborFinset x∩P=∅) := by
  classical
  intro A S R K t P Q edges u uk du x xl
  have xk := (mem_erase.mp xl).2
  have xz : x∈(S∪R)ᶜ := (mem_sdiff.mp xk).1
  obtain ⟨leaf,_,sides⟩ := (star_rows G sat order mass cap four bad a b da db five edges u uk du).2.2.2 x xl
  have xu : G.Adj x u := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show u∈G.neighborFinset x∩K by rw [leaf]; simp)).1
  have high := (four_edge_data G sat order mass cap four bad a b da db five edges).2.1
  have force (T H B : Finset V) (decomp : T∪H=S∪R) (ind : Independent G T) (inside : B⊆T)
      (empty : G.neighborFinset x∩H=∅) : G.neighborFinset x∩B=B \ (G.neighborFinset u∩B) := by
    apply Subset.antisymm
    · intro y hy
      refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
      intro uy
      exact neighbor_independent G sat.prop x u y ((G.mem_neighborFinset _ _).mpr xu) (mem_inter.mp hy).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp uy).1)
    · intro y hy
      obtain ⟨yb,out⟩ := mem_sdiff.mp hy
      have yt := inside yb
      have yw : y∈S∪R := decomp ▸ mem_union_left _ yt
      have ne : x≠y := fun eq => mem_compl.mp xz (eq.symm ▸ yw)
      refine mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,yb⟩
      by_contra missing
      obtain ⟨z,xz',yz⟩ := common_of_nonedge G sat ne missing
      by_cases wz : z∈S∪R
      · rw [←decomp] at wz
        rcases mem_union.mp wz with zt|zh
        · exact ind y yt z zt yz
        · have hm := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz',zh⟩
          rw [empty] at hm; exact notMem_empty z hm
      by_cases za : z∈A
      · exact mem_compl.mp xz (high z za ((G.mem_neighborFinset _ _).mpr xz'.symm))
      have zk : z∈K := mem_sdiff.mpr ⟨mem_compl.mpr wz,za⟩
      have hm := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz',zk⟩
      rw [leaf,mem_singleton] at hm
      exact out (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hm ▸ yz.symm),yb⟩)
  rcases sides with ⟨_,q0⟩|⟨p0,_⟩
  · have eq : S∪Q=S∪R := by ext; simp only [Q,mem_union,mem_sdiff]; tauto
    have ind : Independent G S := fun i hi j hj => neighbor_independent G sat.prop a i j hi hj
    exact Or.inl ⟨force S Q P eq ind sdiff_subset q0,q0⟩
  · have eq : R∪P=S∪R := by ext; simp only [P,mem_union,mem_sdiff]; tauto
    have ind : Independent G R := fun i hi j hj => neighbor_independent G sat.prop b i j hi hj
    exact Or.inr ⟨force R P Q eq ind sdiff_subset p0,p0⟩

#print axioms star_leaf_neighbourhoods

end Erdos23AdjacentNine.ForkCore86
