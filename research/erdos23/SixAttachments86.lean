import TwoHigh86

/-! Excluding the six five-attachment vertices in the two-high residual at 86 edges. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SixAttachments86
open private mask mask_add mask_disjoint neighbor_independent internal_sum Independent
  volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An independent subset of Q is incident to at most half its ordered internal edge count. -/
private theorem independent_incidence (R Q : Finset V) (sub : R⊆Q) (ir : Independent G R) :
    2*(∑ y∈R,(mask G Q y).card)≤∑ y∈Q,(mask G Q y).card := by
  classical
  let T := Q\R
  have split : R∪T=Q := union_sdiff_of_subset sub
  have dis : Disjoint R T := disjoint_left.mpr fun _ hr ht => (mem_sdiff.mp ht).2 hr
  have vol := volume_union G R T dis
  rw [split,independent_zero G R ir,←internal_sum G R T] at vol
  have row (y) : (mask G Q y).card=(mask G R y).card+(mask G T y).card := split ▸ mask_add G y R T dis
  simp_rw [sum_congr (s₁:=R) rfl (fun y _ => row y),sum_add_distrib,independent_zero G R ir,zero_add]
  omega

omit [Fintype V] in
private theorem small_classes {Q X : Finset V} {R M : V → Finset V} {δ : V → ℕ}
    (size : X.card=6) (qc : Q.card=5) (inc : ∀ x∈X,R x⊆Q)
    (deg : ∀ x∈X,(R x).card+δ x=3) (budget : (∑ x∈X,δ x)≤2)
    (apart : ∀ x∈X,∀ z∈X,M x≠M z → Disjoint (R x) (R z))
    (capacity : ∀ x∈X,4*(R x).card≤(R x).card*(X.filter fun z => M z=M x).card+2) :
    ∀ x∈X,∀ z∈X,M x=M z := by
  classical
  obtain ⟨b,hb,db⟩ : ∃ b∈X,δ b=0 := by
    by_contra! h
    have low := sum_le_sum (s:=X) fun x hx => show 1≤δ x by have := h x hx; omega
    rw [sum_const,Nat.nsmul_eq_mul] at low; omega
  have uniform (w) (hw : w∈X) : M w=M b := by
    by_contra diff
    let C := X.filter fun z => M z=M w
    have cw : w∈C := mem_filter.mpr ⟨hw,rfl⟩
    have csub : C⊆X := filter_subset _ _
    have charge (z) (hz : z∈C) : 1≤δ z := by
      have zx := csub hz
      have zb : M z≠M b := fun e => diff ((mem_filter.mp hz).2.symm.trans e)
      have sz := card_le_card (union_subset (inc z zx) (inc b hb))
      rw [card_union_of_disjoint (apart z zx b hb zb),qc] at sz
      have := deg z zx; have := deg b hb; omega
    have stock := sum_le_sum_of_subset (f:=δ) csub
    have spent := sum_le_sum charge
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at spent
    have cap := capacity w hw
    change _≤(R w).card*C.card+2 at cap
    have c2 : C.card≤2 := by omega
    have mul := Nat.mul_le_mul_left (R w).card c2
    have dw := deg w hw
    have single := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) cw
    have one : (R w).card=1 := by omega
    rw [one,Nat.mul_one,Nat.one_mul] at cap
    have left := sum_le_sum (s:=C.erase w) fun z hz => charge z (mem_of_mem_erase hz)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_erase_of_mem cw] at left
    have total := sum_erase_add C δ cw
    omega
  exact fun x hx z hz => (uniform x hx).trans (uniform z hz).symm

/-- For a failed cut with two high vertices, at most five of the eleven residual
vertices can see five of the nine common neighbours of the high twins. -/
theorem five_attachment_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let S := G.neighborFinset a
    let X := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=5
    let L := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=3
    X.card≤5 ∧ (∑ x∈Sᶜ, (8-G.degree x))+L.card≤1 := by
  classical
  intro S X L
  let A := univ.filter fun x => G.degree x=9
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈Sᶜ,δ x
  let B := Sᶜ\A
  let Q := B\X
  let F := Q\L
  let M := mask G S
  obtain ⟨two,twins,small,range,fives,_,clique,spent⟩ := TwoHigh86.twin_profile G sat order mass cap few bad a da
  change A.card=2 at two
  change ∀ z∈A,G.neighborFinset z=S at twins
  change d≤2 at small
  change X.card=4+d+L.card at fives
  change ∀ x∈L,∀ y∈L,x≠y → G.Adj x y at clique
  change ∀ x∈L,d=δ x at spent
  obtain ⟨bc,edges,short,_⟩ := TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da
  change B.card=11 at bc
  change (G.induce (B : Set V)).edgeFinset.card+d=20 at edges
  change L.card+d≤2 at short
  suffices bound : X.card≠6 by change X.card≤5 ∧ d+L.card≤1; omega
  intro xc
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have xf {x} (hx : x∈X) : (M x).card=5 := (mem_filter.mp hx).2
  have lf {x} (hx : x∈L) : (M x).card=3 := (mem_filter.mp hx).2
  have nm {x} (hx : x∈A) : (M x).card=9 := by simp [M,mask,twins x hx,nine]
  have xb : X⊆B := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun ax => by have := xf hx; have := nm ax; omega⟩
  have lq : L⊆Q := fun x hx => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun ax => by have := lf hx; have := nm ax; omega⟩,fun xx => by have := lf hx; have := xf xx; omega⟩
  have split : X∪Q=B := union_sdiff_of_subset xb
  have dis : Disjoint X Q := disjoint_left.mpr fun _ x q => (mem_sdiff.mp q).2 x
  have qc : Q.card=5 := by rw [show Q=B\X from rfl,card_sdiff_of_subset xb,bc,xc]
  have fc : F.card=5-L.card := by rw [show F=Q\L from rfl,card_sdiff_of_subset lq,qc]
  have four {y} (hy : y∈F) : (M y).card=4 := by
    obtain ⟨yq,nl⟩ := mem_sdiff.mp hy
    obtain ⟨yb,nx⟩ := mem_sdiff.mp yq
    obtain ⟨oy,na⟩ := mem_sdiff.mp yb
    obtain ⟨lo,hi⟩ := range y oy na
    change 3≤(M y).card at lo; change (M y).card≤5 at hi
    have ne3 : (M y).card≠3 := fun e => nl (mem_filter.mpr ⟨oy,e⟩)
    have ne5 : (M y).card≠5 := fun e => nx (mem_filter.mpr ⟨oy,e⟩)
    omega
  have ms (x : V) : M x⊆S := inter_subset_right
  have ix : Independent G X := by
    intro x hx z hz adj
    have m := card_le_card (union_subset (inter_subset_right : M x⊆S) (inter_subset_right : M z⊆S))
    change (M x ∪ M z).card≤S.card at m
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S adj),xf hx,xf hz,nine] at m
    omega
  have sameRow {x z y} (hx : x∈X) (hz : z∈X) (hy : y∈F) (xy : G.Adj x y) (zy : G.Adj z y) : M x=M z := by
    have comp (v) (hv : v∈X) (vy : G.Adj v y) : M v=S\M y := by
      apply eq_of_subset_of_card_le (fun u mu => mem_sdiff.mpr ⟨(mem_inter.mp mu).2,fun m => disjoint_left.mp (mask_disjoint G sat.prop S vy) mu m⟩)
      change (S\M y).card≤(M v).card
      rw [card_sdiff_of_subset (ms y),nine,four hy,xf hv]
    exact (comp x hx xy).trans (comp z hz zy).symm
  have apart (x) (hx : x∈X) (z) (hz : z∈X) (ne : M x≠M z) : Disjoint (mask G F x) (mask G F z) :=
    disjoint_left.mpr fun y m n => ne (sameRow hx hz (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp n).1))
  have degB (y) (hy : y∈B) : (M y).card+(mask G X y).card+(mask G Q y).card+δ y=8 := by
    have out := (mem_sdiff.mp hy).1
    have na := (mem_sdiff.mp hy).2
    have le : G.degree y≤8 := by
      have ne : G.degree y≠9 := fun e => na (mem_filter.mpr ⟨mem_univ _,e⟩)
      have := cap y; omega
    have off : mask G Sᶜ y=mask G B y := by
      ext z
      constructor
      · intro h
        obtain ⟨adj,oz⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨adj,mem_sdiff.mpr ⟨oz,fun az => (mem_compl.mp out) (twins z az ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm)⟩⟩
      · exact fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
    have h := mask_add G y S Sᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ y).card=G.degree y by simp [mask],off,←split,mask_add G y X Q dis] at h
    change G.degree y=(M y).card+_ at h
    dsimp only [δ]; omega
  have degX (x) (hx : x∈X) : (mask G Q x).card+δ x=3 := by
    have z : mask G X x=∅ := eq_empty_iff_forall_notMem.mpr fun y m => ix x hx y (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have h := degB x (xb hx)
    rw [xf hx,z,card_empty] at h; omega
  have same : ∀ x∈X,∀ z∈X,M x=M z := by
    by_cases el : L=∅
    · have feq : F=Q := by simp [F,el]
      have dt : d=2 := by rw [el,card_empty] at fives; omega
      have outside : X⊆Sᶜ := xb.trans sdiff_subset
      have stock : (∑ x∈X,δ x)≤d := sum_le_sum_of_subset outside
      apply small_classes (Q:=Q) (R:=mask G Q) (δ:=δ) xc qc (fun _ _ => inter_subset_right) degX (by omega)
      · simpa only [feq] using apart
      intro x hx
      let R := mask G Q x
      let C := X.filter fun z => M z=M x
      have rq : R⊆Q := inter_subset_right
      have ir : Independent G R := fun u hu v hv => neighbor_independent G sat.prop x u v (mem_inter.mp hu).1 (mem_inter.mp hv).1
      have ccap (y) (hy : y∈R) : (mask G X y).card≤C.card := by
        apply card_le_card
        intro z hz
        obtain ⟨ayz,zx⟩ := mem_inter.mp hz
        exact mem_filter.mpr ⟨zx,sameRow zx hx (feq ▸ rq hy) ((G.mem_neighborFinset _ _).mp ayz).symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
      have lower := sum_le_sum (s:=R) (fun y hy => show 4≤C.card+(mask G Q y).card+δ y by
        have h := degB y ((mem_sdiff.mp (rq hy)).1)
        rw [four (feq ▸ rq hy)] at h
        have := ccap y hy; omega)
      simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at lower
      have vv := volume_union G X Q dis
      rw [split,independent_zero G X ix,←internal_sum G X Q] at vv
      have vol := FiveHighParts.induced_volume G B
      change (∑ y∈B,(mask G B y).card)=2*(G.induce (B : Set V)).edgeFinset.card at vol
      have sumX := sum_congr (s₁:=X) rfl degX
      rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,xc] at sumX
      have rs := independent_incidence G R Q rq ir
      have both := sum_le_sum_of_subset (f:=δ) (union_subset outside (rq.trans (sdiff_subset.trans (sdiff_subset : B⊆Sᶜ))))
      rw [sum_union (dis.mono_right rq)] at both
      change _+_≤d at both
      change 4*R.card≤R.card*C.card+2
      omega
    · obtain ⟨l,lh⟩ := nonempty_iff_ne_empty.mpr el
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr el)
      have reg (x) (hx : x∈X) : δ x=0 := by
        have ne : x≠l := by rintro rfl; have := xf hx; have := lf lh; omega
        have s := sum_le_sum_of_subset (f:=δ) (insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp lh).1) : ({x,l}:Finset V)⊆Sᶜ)
        rw [sum_pair ne] at s; have := spent l lh
        change _≤d at s; omega
      have splitQ : L∪F=Q := union_sdiff_of_subset lq
      have sep : Disjoint L F := disjoint_left.mpr fun _ hl hf => (mem_sdiff.mp hf).2 hl
      have counts (x) (hx : x∈X) : (mask G L x).card+(mask G F x).card=3 := by
        have m := degX x hx
        rw [reg x hx,Nat.add_zero,←splitQ,mask_add G x L F sep] at m
        exact m
      have low (x) (hx : x∈X) : 2≤(mask G F x).card := by
        have h : (mask G L x).card≤1 := card_le_one.mpr fun u hu v hv => by
          by_contra ne
          exact neighbor_independent G sat.prop x u v (mem_inter.mp hu).1 (mem_inter.mp hv).1 (clique u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 ne)
        have := counts x hx; omega
      intro x hx z hz
      by_contra ne
      have disj (u) (hu : u∈X) (v) (hv : v∈X) (h : M u≠M v) : (mask G F u).card+(mask G F v).card≤F.card := by
        rw [←card_union_of_disjoint (apart u hu v hv h)]
        exact card_le_card (union_subset inter_subset_right inter_subset_right)
      have bound := disj x hx z hz ne
      have := low x hx; have := low z hz
      have one : L.card=1 := by omega
      have Ls : L={l} := eq_singleton_iff_unique_mem.mpr ⟨lh,fun y hy => card_le_one.mp one.le y hy l lh⟩
      have see (u) (hu : u∈X) : l∈G.neighborFinset u := by
        have hi : (mask G F u).card≤2 := by
          by_cases eq : M u=M x
          · have := disj u hu z hz (fun h => ne (eq.symm.trans h)); omega
          · have := disj u hu x hx eq; omega
        have cnt := counts u hu
        obtain ⟨v,hm⟩ := card_pos.mp (show 0<(mask G L u).card by omega)
        have vl := (mem_inter.mp hm).2
        rw [Ls,mem_singleton] at vl
        exact vl ▸ (mem_inter.mp hm).1
      have xsub : X⊆G.neighborFinset l := fun u hu => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (see u hu)).symm
      have sep' : Disjoint X (M l) := disjoint_left.mpr fun _ xm mm => (mem_compl.mp (mem_filter.mp xm).1) (mem_inter.mp mm).2
      have dl := card_le_card (union_subset xsub (inter_subset_left : M l⊆G.neighborFinset l))
      change (X∪M l).card≤(G.neighborFinset l).card at dl
      rw [card_union_of_disjoint sep',xc,lf lh,G.card_neighborFinset_eq_degree] at dl
      have na := (mem_sdiff.mp (mem_sdiff.mp (lq lh)).1).2
      have nineL : G.degree l=9 := by have := cap l; omega
      exact na (mem_filter.mpr ⟨mem_univ _,nineL⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  let T := S\M x
  have size : T.card=4 := by rw [show T=S\M x from rfl,card_sdiff_of_subset (ms x),nine,xf hx]
  have sep : Disjoint X T := disjoint_left.mpr fun _ hy ht => (mem_compl.mp (mem_filter.mp hy).1) (mem_sdiff.mp ht).1
  have off (y) (hy : y∈X) (z) (hz : z∈T) (yz : G.Adj y z) : False := by
    have m : z∈M y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,(mem_sdiff.mp hz).1⟩
    exact (mem_sdiff.mp hz).2 (same y hy x hx ▸ m)
  have independent : Independent G (X∪T) := by
    intro u hu v hv uv
    rcases mem_union.mp hu with xu|tu <;> rcases mem_union.mp hv with xv|tv
    · exact ix u xu v xv uv
    · exact off u xu v tv uv
    · exact off v xv u tu uv.symm
    · exact neighbor_independent G sat.prop a u v (mem_sdiff.mp tu).1 (mem_sdiff.mp tv).1 uv
  have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  change (∑ x,δ x)=A.card+4 at total
  have bound := sum_le_sum_of_subset (f:=δ) (subset_univ (X∪T))
  have floor := sum_le_sum (s:=X∪T) (fun y _ => show 8≤G.degree y+δ y by dsimp [δ]; omega)
  rw [sum_const,Nat.nsmul_eq_mul,card_union_of_disjoint sep,xc,size,sum_add_distrib] at floor
  have eq := independent_identity G (X∪T) independent
  apply bad
  exact ⟨fun y => decide (y∈X∪T),by omega⟩

#print axioms five_attachment_bound
/-- The original cut bound holds in three cases: at most eighteen residual
edges, two three-attachments, or a three-attachment and at most nineteen residual edges. -/
theorem cut_from_residual (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2) (a : V) (da : G.degree a=9)
    (condition : let S := G.neighborFinset a
                 let A := univ.filter fun x => G.degree x=9
                 let B := Sᶜ\A
                 let L := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=3
                 let e := (G.induce (B : Set V)).edgeFinset.card
                 e≤18 ∨ 2≤L.card ∨ (e≤19 ∧ L.Nonempty)) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let S := G.neighborFinset a
  let A := univ.filter fun x => G.degree x=9
  let B := Sᶜ\A
  let L := Sᶜ.filter fun x => (G.neighborFinset x∩S).card=3
  let e := (G.induce (B : Set V)).edgeFinset.card
  let d := ∑ x∈Sᶜ,(8-G.degree x)
  have balance := (TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da).2.1
  change e+d=20 at balance
  have bound := (five_attachment_bound G sat order mass cap few bad a da).2
  change d+L.card≤1 at bound
  change e≤18 ∨ 2≤L.card ∨ (e≤19 ∧ L.Nonempty) at condition
  rcases condition with h|h|⟨_,hl⟩
  · omega
  · omega
  · have := card_pos.mpr hl; omega

#print axioms cut_from_residual
end Erdos23AdjacentNine.SixAttachments86
