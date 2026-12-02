import FivePoint86

/-! A five-vertex core with at least five edges suffices for the seventeen-edge cut. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CoreSix86
open private Independent mono mask mask_add mask_disjoint neighbor_independent volume_peel
  independent_zero FiveHighParts.induced_volume FiveHighParts.missing_cross from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At most one missing exclusive pair or deficit unit remains. Adjacent core
vertices must consequently see opposite exclusive sides, each seeing only one. -/
private theorem opposite {p q r s d m : ℕ} (left : p+r≤4) (right : q+s≤4)
    (load : 6≤p+q+r+s+d) (holes : p*q+r*s≤m) (budget : d+m≤1) :
    (0<p ∧ q=0 ∧ r=0 ∧ 0<s) ∨ (p=0 ∧ 0<q ∧ 0<r ∧ s=0) := by
  have pure (p q r s : ℕ) (left : p+r≤4) (right : q+s≤4) (load : 6≤p+q+r+s+d)
      (holes : p*q+r*s≤m) : p=0 ∨ q=0 := by
    by_contra! both
    have pp : p≤p*q := by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    have qq : q≤p*q := by simpa using Nat.mul_le_mul_right q (show 1≤p by omega)
    have other : r*s=0 := by omega
    rcases Nat.mul_eq_zero.mp other with h|h <;> omega
  have a := pure p q r s left right load holes
  have b := pure r s p q (by omega) (by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 1800000 in
/-- Five or six edges in the core force the target cut in the four-high case. -/
theorem dense_core_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    5≤t → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A S R K t dense
  by_contra bad
  let F := S∩R
  let P := S \ R
  let Q := R \ S
  let e := ∑ q∈Q,(G.neighborFinset q∩P).card
  let W := S∪R
  let Z := Wᶜ
  let n (U : Finset V) (z : V) := (mask G U z).card
  let δ (z : V) := 8-G.degree z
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
  let D := ∑ z∈K,δ z
  let M := 16-e
  have budget : D+M≤1 := by change t+D+M=6 at balance; omega
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have rect (x : V) : n P x*n Q x≤M := by
    have h := (FiveHighParts.missing_cross G B sat.prop x).1
    change e+n P x*n Q x≤P.card*Q.card at h
    rw [p4,q4] at h; dsimp only [M]; omega
  have bothRect {x y : V} (xy : G.Adj x y) : n P x*n Q x+n P y*n Q y≤M := by
    have h := (FiveHighParts.missing_cross G B sat.prop x).2 y xy
    change e+n P x*n Q x+n P y*n Q y≤P.card*Q.card at h
    rw [p4,q4] at h; dsimp only [M]; omega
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
  have floor (x) : 8≤G.degree x+δ x := by dsimp [δ]; omega
  have along {x y : V} (xk : x∈K) (yk : y∈K) (xy : G.Adj x y) :
      (0<n P x ∧ n Q x=0 ∧ n P y=0 ∧ 0<n Q y) ∨ (n P x=0 ∧ 0<n Q x ∧ 0<n P y ∧ n Q y=0) := by
    have f := apart F xy; have k := apart K xy
    have dx := part x xk; have dy := part y yk
    have cost := sum_le_sum_of_subset (f:=δ) (show ({x,y}:Finset V)⊆K from insert_subset xk (singleton_subset_iff.mpr yk))
    rw [sum_pair xy.ne] at cost
    change δ x+δ y≤D at cost
    have fx := floor x; have fy := floor y
    exact opposite (by simpa only [p4] using apart P xy) (by simpa only [q4] using apart Q xy)
      (by omega) (bothRect xy) budget
  have oneSide (x) (xz : x∈Z) : n P x=0 ∨ n Q x=0 := by
    by_cases h : x∈A
    · rcases types x h with eq|eq
      · right; change (G.neighborFinset x∩Q).card=0; rw [eq,disjoint_iff_inter_eq_empty.mp cw,card_empty]
      · left; change (G.neighborFinset x∩P).card=0
        have dis : Disjoint R P := disjoint_left.mpr fun z hz hp => (mem_sdiff.mp hp).2 hz
        rw [eq,disjoint_iff_inter_eq_empty.mp dis,card_empty]
    have xk : x∈K := mem_sdiff.mpr ⟨xz,h⟩
    by_contra! mixed
    have rr := rect x
    have pp : n P x≤n P x*n Q x := by simpa using Nat.mul_le_mul_left (n P x) (show 1≤n Q x by omega)
    have qq : n Q x≤n P x*n Q x := by simpa using Nat.mul_le_mul_right (n Q x) (show 1≤n P x by omega)
    have deg := part x xk
    have noK : n K x=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => by
      have row := along xk (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      omega)
    have nf : n F x≤5 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=F))).trans_eq five
    have spent : δ x≤D := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) xk
    have := floor x
    omega
  -- Colour P and Q oppositely. Each outside vertex takes the colour opposite
  -- its exclusive neighbours, and the two ends of every outside edge differ.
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
  have proper {x y} (xf : x∈Fᶜ) (yf : y∈Fᶜ) (xy : G.Adj x y) : c x≠c y := by
    rcases blocks xf with xp|xq|xz
    · exact fromP xp yf xy
    · exact fromQ xq yf xy
    rcases blocks yf with yp|yq|yz
    · exact Ne.symm (fromP yp xf xy.symm)
    · exact Ne.symm (fromQ yq xf xy.symm)
    have xk : x∈K := mem_sdiff.mpr ⟨xz,fun h => mem_compl.mp yz (highIn x h ((G.mem_neighborFinset _ _).mpr xy))⟩
    have yk : y∈K := mem_sdiff.mpr ⟨yz,fun h => mem_compl.mp xz (highIn y h ((G.mem_neighborFinset _ _).mpr xy.symm))⟩
    rw [zColor xz,zColor yz]
    rcases along xk yk xy with h|h
    · simp [h.1.ne',h.2.2.1]
    · simp [h.1,h.2.2.1.ne']
  have zero : lossOn G Fᶜ c=0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
    simp [mono,show ¬(G.Adj x y ∧ c x=c y) from fun h => proper hx hy h.1 h.2]
  -- Four independent neighbours in the five-set would cover all its edges
  -- by the single remaining vertex, which can cover at most four.
  have capF (f) (hf : f∈F) : G.degree f≤7 := by
    let I := mask G K f
    let C := K \ I
    have ik : I⊆K := inter_subset_right
    have ic : Disjoint I C := disjoint_left.mpr fun _ hi hc => (mem_sdiff.mp hc).2 hi
    have cover : I∪C=K := union_sdiff_of_subset ik
    have ind : Independent G I := fun x hx y hy => neighbor_independent G sat.prop f x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have each (z) (hz : z∈C) : n K z≤4 := by
      have zk : z∈K := (mem_sdiff.mp hz).1
      have sub : mask G K z⊆K.erase z := fun i hi => mem_erase.mpr
        ⟨((G.mem_neighborFinset z i).mp (mem_inter.mp hi).1).ne.symm,(mem_inter.mp hi).2⟩
      have lim := card_le_card sub
      rw [card_erase_of_mem zk,k5] at lim; exact lim
    have floor := volume_peel G I C ic
    rw [cover,independent_zero G I ind] at floor
    have vol := FiveHighParts.induced_volume G K
    change (∑ z∈K,n K z)=2*t at vol
    change (∑ z∈K,n K z)+_=0+2*(∑ z∈C,n K z) at floor
    have bound := sum_le_sum (s:=C) each
    simp only [sum_const,Nat.nsmul_eq_mul] at bound
    have sizes := card_union_of_disjoint ic
    rw [cover,k5] at sizes
    have three : I.card≤3 := by omega
    have eq : n Z f=G.degree f := by change (G.neighborFinset f∩Z).card=_; rw [inter_eq_left.mpr (fOutside hf),G.card_neighborFinset_eq_degree]
    have partF : n Z f=n K f+n A f := splitZ ▸ mask_add G f K A ka
    have na : n A f≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset f) (s₂:=A))).trans_eq four
    change n K f≤3 at three
    omega
  obtain ⟨color,cut⟩ := extend_cut G Fᶜ F c disjoint_compl_left
  rw [union_comm,union_compl,zero,zero_add] at cut
  have bound := sum_le_sum (s:=F) (fun f hf => show 2*(G.degree f/2)≤6 by have := capF f hf; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,five] at bound
  exact bad ⟨color,by omega⟩

#print axioms dense_core_cut

/-- The five-vertex core in any remaining obstruction has one to four edges. -/
theorem core_edge_range (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    1≤t ∧ t≤4 := by
  classical
  intro A S R K t
  have base := FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five
  refine ⟨base.2.1,?_⟩
  by_contra! many
  exact bad (dense_core_cut G sat order mass cap four a b da db five many)

#print axioms core_edge_range

/-- The five common neighbours include a vertex seeing an independent triple
of the core. The two remaining core vertices then determine a bipartition. -/
theorem core_bipartite (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let F := S∩R
    let K := (S∪R)ᶜ \ A
    (∃ f∈F, 3≤(G.neighborFinset f∩K).card) ∧
      ∃ c : V → Bool, ∀ x∈K,∀ y∈K,G.Adj x y → c x≠c y := by
  classical
  intro A S R F K
  change F.card=5 at five
  change A.card=4 at four
  have k5 : K.card=5 := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).1
  let δ (x : V) := 8-G.degree x
  have budget : (∑ x,δ x)=A.card+4 :=
    (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  have large : ∃ f∈F,7≤G.degree f := by
    by_contra! small
    have lower := sum_le_sum (s:=F) (fun x hx => show 2≤δ x by dsimp [δ]; have := small x hx; omega)
    simp only [sum_const,Nat.nsmul_eq_mul,five] at lower
    have upper := sum_le_sum_of_subset (f:=δ) (subset_univ F)
    omega
  obtain ⟨f,hf,deg⟩ := large
  let N := G.neighborFinset f∩K
  have sub : G.neighborFinset f⊆A∪N := by
    intro x hx
    by_cases xa : x∈A
    · exact mem_union_left _ xa
    have outside : x∉S∪R := fun h => (mem_union.mp h).elim
      (fun xs => neighbor_independent G sat.prop a f x (mem_inter.mp hf).1 xs ((G.mem_neighborFinset _ _).mp hx))
      (fun xr => neighbor_independent G sat.prop b f x (mem_inter.mp hf).2 xr ((G.mem_neighborFinset _ _).mp hx))
    exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_compl.mpr outside,xa⟩⟩)
  have lim := (card_le_card sub).trans (card_union_le A N)
  rw [G.card_neighborFinset_eq_degree,four] at lim
  have n3 : 3≤N.card := by omega
  refine ⟨⟨f,hf,n3⟩,?_⟩
  obtain ⟨I,subI,size⟩ := exists_subset_card_eq n3
  have ik : I⊆K := subI.trans inter_subset_right
  have ind : Independent G I := fun x hx y hy =>
    neighbor_independent G sat.prop f x y (mem_inter.mp (subI hx)).1 (mem_inter.mp (subI hy)).1
  have two : (K \ I).card=2 := by rw [card_sdiff_of_subset ik,k5,size]
  obtain ⟨u,v,uv,cover⟩ := card_eq_two.mp two
  have pair (x) (hx : x∈K) : x∈I ∨ x=u ∨ x=v := by
    by_cases h : x∈I
    · exact Or.inl h
    have outside := mem_sdiff.mpr ⟨hx,h⟩
    rw [cover] at outside
    exact Or.inr (by simpa using outside)
  have hu : u∉I := (mem_sdiff.mp (show u∈K \ I by rw [cover]; simp)).2
  have hv : v∉I := (mem_sdiff.mp (show v∈K \ I by rw [cover]; simp)).2
  by_cases edge : G.Adj u v
  · let c (x : V) := decide (x=u ∨ (x∈I ∧ ¬G.Adj u x))
    have cu : c u=true := by simp [c]
    have cv : c v=false := by simp [c,uv.symm,hv]
    have leftEnd {x} (hx : x∈I) (ux : G.Adj u x) : c x=false := by
      simp [c,ux,show x≠u from fun eq => hu (eq ▸ hx)]
    have rightEnd {x} (hx : x∈I) (vx : G.Adj v x) : c x=true := by
      have ux := neighbor_independent G sat.prop v u x ((G.mem_neighborFinset _ _).mpr edge.symm)
        ((G.mem_neighborFinset _ _).mpr vx)
      simp [c,hx,ux]
    refine ⟨c,?_⟩
    intro x xk y yk xy
    rcases pair x xk with xi|rfl|rfl <;> rcases pair y yk with yi|rfl|rfl
    · exact (ind _ xi _ yi xy).elim
    · simp [leftEnd xi xy.symm,cu]
    · simp [rightEnd xi xy.symm,cv]
    · simp [cu,leftEnd yi xy]
    · exact (xy.ne rfl).elim
    · simp [cu,cv]
    · simp [cv,rightEnd yi xy]
    · simp [cu,cv]
    · exact (xy.ne rfl).elim
  · refine ⟨fun x => decide (x∈I),?_⟩
    intro x xk y yk xy
    rcases pair x xk with xi|rfl|rfl <;> rcases pair y yk with yi|rfl|rfl
    · exact (ind _ xi _ yi xy).elim
    · simp [xi,hu]
    · simp [xi,hv]
    · simp [hu,yi]
    · exact (xy.ne rfl).elim
    · exact (edge xy).elim
    · simp [hv,yi]
    · exact (edge xy.symm).elim
    · exact (xy.ne rfl).elim

#print axioms core_bipartite

end Erdos23AdjacentNine.CoreSix86
