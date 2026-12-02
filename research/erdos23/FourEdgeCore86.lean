import CoreSix86

/-! Four-edge cores of maximum degree two force the seventeen-edge cut. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourEdgeCore86
open private Independent mono mask mask_add mask_disjoint neighbor_independent volume_peel
  two_side_loss split_row_coloring independent_zero FiveHighParts.induced_volume FiveHighParts.missing_cross from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)


private theorem opposite {p q r s d m : ℕ} (left : p+r≤4) (right : q+s≤4)
    (load : 7≤p+q+r+s+d) (holes : p*q+r*s≤m) (budget : d+m≤2) :
    (0<p ∧ q=0 ∧ r=0 ∧ 0<s) ∨ (p=0 ∧ 0<q ∧ 0<r ∧ s=0) := by
  have cost (u v : ℕ) (hu : 0<u) (hv : 0<v) : u+v≤u*v+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    simp only [Nat.succ_mul,Nat.mul_succ]; omega
  have pure (p q r s : ℕ) (left : p+r≤4) (right : q+s≤4) (load : 7≤p+q+r+s+d)
      (holes : p*q+r*s≤m) : p=0 ∨ q=0 := by
    by_contra! both
    have pp : p≤p*q := by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    have qq : q≤p*q := by simpa using Nat.mul_le_mul_right q (show 1≤p by omega)
    by_cases hr : r=0
    · omega
    by_cases hs : s=0
    · omega
    have := cost p q (by omega) (by omega)
    have := cost r s (by omega) (by omega)
    omega
  have first := pure p q r s left right load holes
  have second := pure r s p q (by omega) (by omega) (by omega) (by omega)
  omega

/-- Extend a proper colouring across an independent set with at most three
attachments per vertex to the coloured part. Each vertex costs at most one edge. -/
private theorem extend_sparse_rows (U I : Finset V) (sub : I⊆U) (ind : Independent G I)
    (c : V → Bool) (proper : ∀ x∈U \ I,∀ y∈U \ I,G.Adj x y → c x≠c y)
    (three : ∀ x∈I,(mask G (U \ I) x).card≤3) :
    ∃ d : V → Bool,lossOn G U d≤2*I.card := by
  classical
  let T := U \ I
  let L := T.filter fun x => c x=true
  let R := T.filter fun x => c x=false
  have sep : Disjoint L R := disjoint_left.mpr fun x hl hr => by
    have := (mem_filter.mp hl).2; have := (mem_filter.mp hr).2; simp_all
  have split : L∪R=T := by
    ext x; simp only [L,R,mem_union,mem_filter]; cases c x <;> simp
  have li : Independent G L := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have ri : Independent G R := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have dis : Disjoint (L∪R) I := by rw [split]; exact disjoint_left.mpr fun x hx => (mem_sdiff.mp hx).2
  obtain ⟨d,loss⟩ := split_row_coloring G L R I sep dis li ind
  have union : T∪I=U := by rw [union_comm]; exact union_sdiff_of_subset sub
  rw [split,union] at loss
  have zero : (∑ x∈R,(mask G R x).card)=0 := sum_eq_zero fun x hx => card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy => ri x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have limit := sum_le_sum (s:=I) (fun x hx => show min (mask G L x).card (mask G R x).card≤1 by
    have eq := mask_add G x L R sep; rw [split] at eq
    have := three x hx; change (mask G T x).card≤3 at this; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at limit
  exact ⟨d,by omega⟩

set_option maxHeartbeats 2400000 in
/-- A four-edge core with internal maximum degree two forces the target cut. -/
theorem degree_two_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card
    t=4 → (∀ x∈K,(G.neighborFinset x∩K).card≤2) → ∃ c : V → Bool,lossOn G univ c≤34 := by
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
  have budget : D+M≤2 := by change t+D+M=6 at balance; omega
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
    have kx : n K x≤2 := low x xk; have ky : n K y≤2 := low y yk
    exact opposite (by simpa only [p4] using apart P xy) (by simpa only [q4] using apart Q xy)
      (by omega) (bothRect xy) budget

  let I := K.filter fun x => 0<n P x ∧ 0<n Q x
  have alone {x} (hx : x∈I) : n K x=0 := by
    obtain ⟨xk,px,qx⟩ := mem_filter.mp hx
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => by
      have := along xk (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      omega)
  have smallI : I.card≤1 := by
    have sub : I⊆K := filter_subset _ _
    have split : I∪(K \ I)=K := union_sdiff_of_subset sub
    have dis : Disjoint I (K \ I) := disjoint_left.mpr fun _ hx hi => (mem_sdiff.mp hi).2 hx
    have vol := FiveHighParts.induced_volume G K
    change (∑ x∈K,n K x)=2*t at vol
    have pieces := sum_union (f:=n K) dis
    rw [split,sum_eq_zero (s:=I) (fun x hx => alone hx),zero_add] at pieces
    have lim := sum_le_sum (s:=K \ I) (fun x hx => low x (mem_sdiff.mp hx).1)
    change (∑ x∈K \ I,n K x)≤_ at lim
    simp only [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub] at lim
    omega
  have oneSide (x) (xz : x∈Z) (keep : x∉I) : n P x=0 ∨ n Q x=0 := by
    by_cases h : x∈A
    · rcases types x h with eq|eq
      · right; change (G.neighborFinset x∩Q).card=0; rw [eq,disjoint_iff_inter_eq_empty.mp cw,card_empty]
      · left; change (G.neighborFinset x∩P).card=0
        have dis : Disjoint R P := disjoint_left.mpr fun z hz hp => (mem_sdiff.mp hp).2 hz
        rw [eq,disjoint_iff_inter_eq_empty.mp dis,card_empty]
    have xk : x∈K := mem_sdiff.mpr ⟨xz,h⟩
    by_contra! mixed
    exact keep (mem_filter.mpr ⟨xk,by omega,by omega⟩)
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
  have fromQ {x y} (xq : x∈Q) (yf : y∈Fᶜ) (keep : y∉I) (xy : G.Adj x y) : c x≠c y := by
    rw [qColor xq]
    rcases blocks yf with yp|yq|yz
    · simp [pColor yp]
    · exact (isQ x xq y yq xy).elim
    · have pos : 0<n Q y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xq⟩⟩
      simp [zColor yz,(oneSide y yz keep).resolve_right pos.ne']
  have proper (x) (hx : x∈Fᶜ \ I) (y) (hy : y∈Fᶜ \ I) (xy : G.Adj x y) : c x≠c y := by
    obtain ⟨xf,xkeep⟩ := mem_sdiff.mp hx; obtain ⟨yf,ykeep⟩ := mem_sdiff.mp hy
    rcases blocks xf with xp|xq|xz
    · exact fromP xp yf xy
    · exact fromQ xq yf ykeep xy
    rcases blocks yf with yp|yq|yz
    · exact Ne.symm (fromP yp xf xy.symm)
    · exact Ne.symm (fromQ yq xf xkeep xy.symm)
    have xk : x∈K := mem_sdiff.mpr ⟨xz,fun h => mem_compl.mp yz (highIn x h ((G.mem_neighborFinset _ _).mpr xy))⟩
    have yk : y∈K := mem_sdiff.mpr ⟨yz,fun h => mem_compl.mp xz (highIn y h ((G.mem_neighborFinset _ _).mpr xy.symm))⟩
    rw [zColor xz,zColor yz]
    rcases along xk yk xy with h|h
    · simp [h.1.ne',h.2.2.1]
    · simp [h.1,h.2.2.1.ne']

  have inside : I⊆Fᶜ := fun x hi => mem_compl.mpr fun hf =>
    mem_compl.mp (mem_sdiff.mp (mem_filter.mp hi).1).1 (mem_union_left _ (mem_inter.mp hf).1)
  have iInd : Independent G I := fun x hx y hy xy => by
    have pos : 0<n K x := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_filter.mp hy).1⟩⟩
    have := alone hx; omega
  have rows (x) (hx : x∈I) : (mask G (Fᶜ \ I) x).card≤3 := by
    obtain ⟨xk,px,qx⟩ := mem_filter.mp hx
    have sub : mask G (Fᶜ \ I) x⊆mask G P x∪mask G Q x := by
      intro y hy
      obtain ⟨adj,rest⟩ := mem_inter.mp hy
      rcases blocks (mem_sdiff.mp rest).1 with yp|yq|yz
      · exact mem_union_left _ (mem_inter.mpr ⟨adj,yp⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨adj,yq⟩)
      by_cases ya : y∈A
      · exact (noHigh xk ya ((G.mem_neighborFinset _ _).mp adj)).elim
      have pos : 0<n K x := card_pos.mpr ⟨y,mem_inter.mpr ⟨adj,mem_sdiff.mpr ⟨yz,ya⟩⟩⟩
      have := alone hx; omega
    have bound := (card_le_card sub).trans (card_union_le _ _)
    change _≤n P x+n Q x at bound
    have prod := rect x
    have num (a b : ℕ) (ap : 0<a) (bp : 0<b) (h : a*b≤2) : a+b≤3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
      simp only [Nat.succ_mul,Nat.mul_succ] at h; omega
    exact bound.trans (num _ _ px qx (by omega))
  obtain ⟨cc,cost⟩ := extend_sparse_rows G Fᶜ I inside iInd c proper rows
  -- Four independent neighbours in the five-set would cover all its edges
  -- by the single remaining vertex, which can cover at most two.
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
    have bound := sum_le_sum (s:=C) (fun x hx => show n K x≤2 from low x (mem_sdiff.mp hx).1)
    simp only [sum_const,Nat.nsmul_eq_mul] at bound
    have sizes := card_union_of_disjoint ic
    rw [cover,k5] at sizes
    have three : I.card≤3 := by omega
    have eq : n Z f=G.degree f := by change (G.neighborFinset f∩Z).card=_; rw [inter_eq_left.mpr (fOutside hf),G.card_neighborFinset_eq_degree]
    have partF : n Z f=n K f+n A f := splitZ ▸ mask_add G f K A ka
    have na : n A f≤4 := (card_le_card (inter_subset_right (s₁:=G.neighborFinset f) (s₂:=A))).trans_eq four
    change n K f≤3 at three
    omega
  obtain ⟨color,cut⟩ := extend_cut G Fᶜ F cc disjoint_compl_left
  rw [union_comm,union_compl] at cut
  have bound := sum_le_sum (s:=F) (fun f hf => show 2*(G.degree f/2)≤6 by have := capF f hf; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,five] at bound
  exact bad ⟨color,by omega⟩

#print axioms degree_two_cut

set_option maxHeartbeats 1200000 in
/-- At four edges the core is a star or is obtained by subdividing one edge
of a three-leaf star. In the second case the two displayed vertices cover every edge. -/
theorem branch_at_four (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let K := (S∪R)ᶜ \ A
    let t := (G.induce (K : Set V)).edgeFinset.card

    t=4 → ∃ u∈K, (G.neighborFinset u∩K).card=4 ∨
      ((G.neighborFinset u∩K).card=3 ∧ ∃ v∈K,v≠u ∧ ¬G.Adj u v ∧
       (G.neighborFinset v∩K).card=1 ∧
       ∀ x∈K,∀ y∈K,G.Adj x y → x=u ∨ x=v ∨ y=u ∨ y=v) := by
  classical
  intro A S R K t edges
  have k5 : K.card=5 := (FivePoint86.five_vertex_core G sat order mass cap four bad a b da db five).1
  have high : ∃ u∈K,3≤(G.neighborFinset u∩K).card := by
    by_contra! low
    exact bad (degree_two_cut G sat order mass cap four a b da db five edges (fun x hx => by change (G.neighborFinset x∩K).card≤2; have := low x hx; omega))
  obtain ⟨u,uk,three⟩ := high
  let L := G.neighborFinset u∩K
  have lu : u∉L := fun h => G.loopless.irrefl u ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have lk : L⊆K := inter_subset_right
  let B := insert u L
  have bk : B⊆K := insert_subset uk lk
  have lim := card_le_card bk
  have bs : B.card=L.card+1 := card_insert_of_notMem lu
  change 3≤L.card at three
  refine ⟨u,uk,?_⟩
  by_cases star : L.card=4
  · exact Or.inl star
  have l3 : L.card=3 := by omega
  right; refine ⟨l3,?_⟩
  have one : (K \ B).card=1 := by rw [card_sdiff_of_subset bk,k5,bs,l3]
  obtain ⟨v,eq⟩ := card_eq_one.mp one
  have vin : v∈K \ B := by rw [eq]; simp
  obtain ⟨vk,out⟩ := mem_sdiff.mp vin
  have vu : v≠u := fun h => out (h ▸ mem_insert_self _ _)
  have vl : v∉L := fun h => out (mem_insert_of_mem h)
  have uv : ¬G.Adj u v := fun h => vl (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,vk⟩)
  let C : Finset V := {u,v}
  have rest : B∪{v}=K := eq ▸ union_sdiff_of_subset bk
  have cover : L∪C=K := calc
    L∪C=B∪{v} := by
      ext x
      simp only [C,B,mem_union,mem_insert,mem_singleton]
      simp only [or_assoc,or_left_comm,or_comm]
    _=K := rest
  have dis : Disjoint L C := disjoint_left.mpr fun x hx h => by
    rcases mem_insert.mp h with rfl|h
    · exact lu hx
    · exact vl (mem_singleton.mp h ▸ hx)
  have iL : Independent G L := fun x hx y hy => neighbor_independent G sat.prop u x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have iC : Independent G C := by
    intro x hx y hy xy
    simp only [C,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact xy.ne rfl
    · exact uv xy
    · exact uv xy.symm
    · exact xy.ne rfl
  have vol := FiveHighParts.induced_volume G K
  change (∑ x∈K,(mask G K x).card)=2*t at vol
  have count := volume_peel G L C dis
  rw [cover,vol,independent_zero G C iC,independent_zero G L iL] at count
  change 2*t+0=0+2*(∑ z∈{u,v},(mask G K z).card) at count
  rw [sum_pair vu.symm] at count
  change (mask G K u).card=3 at l3
  refine ⟨v,vk,vu,uv,by change (mask G K v).card=1; omega,?_⟩
  intro x xk y yk xy
  rw [←cover] at xk yk
  rcases mem_union.mp xk with xl|xc
  · rcases mem_union.mp yk with yl|yc
    · exact (iL x xl y yl xy).elim
    · simp only [C,mem_insert,mem_singleton] at yc; tauto
  · simp only [C,mem_insert,mem_singleton] at xc; tauto

#print axioms branch_at_four

/-- Colouring the union of the two high neighbourhoods against its complement
forces the core to have at least two more edges than missing exclusive pairs. -/
theorem sparse_core_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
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
    let e := ∑ q∈Q,(G.neighborFinset q∩P).card
    2+(16-e)≤t ∧ t≤4 := by
  classical
  intro A S R K t P Q e
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have cover (x) (hx : x∈A) : G.neighborFinset x⊆R∪S := by
    rcases FivePoint86.two_types_at_pair G sat order mass cap four bad a b da db five x (mem_filter.mp hx).2 with eq|eq
    · rw [eq]; exact subset_union_right
    · rw [eq]; exact subset_union_left
  have outside : A⊆(R∪S)ᶜ := fun x hx => mem_compl.mpr fun h => (mem_union.mp h).elim
    (fun hr => ia b hb x hx ((G.mem_neighborFinset _ _).mp hr))
    (fun hs => ia a ha x hx ((G.mem_neighborFinset _ _).mp hs))
  have ir : Independent G R := fun x hx y hy => neighbor_independent G sat.prop b x y hx hy
  have is : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have h := two_side_loss G ir is cover outside
  have rest : Aᶜ \ (R∪S)=K := by ext; simp only [K,mem_sdiff,mem_compl,mem_union]; tauto
  change lossOn G univ (fun x => decide (x∈R∪S))=2*e+∑ x∈Aᶜ \ (R∪S),(mask G (Aᶜ \ (R∪S)) x).card at h
  have vol := FiveHighParts.induced_volume G K
  change (∑ x∈K,(mask G K x).card)=2*t at vol
  rw [rest,vol] at h
  have fail : 17<e+t := by by_contra! le; exact bad ⟨_,h.le.trans (by omega)⟩
  have ps := card_sdiff_add_card_inter S R
  have qs := card_sdiff_add_card_inter R S
  rw [inter_comm R S] at qs
  change P.card+(G.neighborFinset a∩G.neighborFinset b).card=S.card at ps
  change Q.card+(G.neighborFinset a∩G.neighborFinset b).card=R.card at qs
  have s9 : S.card=9 := (G.card_neighborFinset_eq_degree _).trans da
  have r9 : R.card=9 := (G.card_neighborFinset_eq_degree _).trans db
  have p4 : P.card=4 := by omega
  have q4 : Q.card=4 := by omega
  have bound := sum_le_sum (s:=Q) (fun q _ => card_le_card (inter_subset_right (s₁:=G.neighborFinset q) (s₂:=P)))
  change e≤_ at bound
  rw [sum_const,Nat.nsmul_eq_mul,q4,p4] at bound
  exact ⟨by omega,(CoreSix86.core_edge_range G sat order mass cap four bad a b da db five).2⟩

#print axioms sparse_core_budget

end Erdos23AdjacentNine.FourEdgeCore86
