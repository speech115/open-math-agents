import SixAttachments86

/-! The nineteen-edge residual of two degree-nine twins. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NineteenResidual86
open private mask mask_add mask_disjoint neighbor_independent Independent volume_union internal_sum
  independent_zero FiveHighParts.induced_volume from AdjacentNine
open private SixAttachments86.independent_incidence from SixAttachments86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem join_independent {U W : Finset V} (hu : Independent G U) (hw : Independent G W)
    (off : ∀ x∈U,∀ y∈W,¬G.Adj x y) : Independent G (U∪W) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hu x hx y hy xy
  · exact off x hx y hy xy
  · exact off y hy x hx xy.symm
  · exact hw x hx y hy xy

/-- If a six-vertex graph has at least four edges, each independent triple has
a vertex adjacent to its complement. The other three vertices hold at most three edges. -/
private theorem edge_at_triple {Q U : Finset V} (qc : Q.card=6) (sub : U⊆Q) (uc : U.card=3)
    (volume : 8≤∑ y∈Q,(mask G Q y).card) (iu : Independent G U) :
    ∃ y∈U,∃ z∈Q\U,G.Adj y z := by
  classical
  by_contra! no
  let T := Q\U
  have split : U∪T=Q := union_sdiff_of_subset sub
  have sep : Disjoint U T := disjoint_left.mpr fun _ u t => (mem_sdiff.mp t).2 u
  have tc : T.card=3 := by rw [show T=Q\U from rfl,card_sdiff_of_subset sub,qc,uc]
  have cross (z) (hz : z∈T) : (mask G U z).card=0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun y m => no y (mem_inter.mp m).2 z hz ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have row (z) (hz : z∈T) : (mask G T z).card≤2 := by
    have h := card_le_card (show mask G T z⊆T.erase z from fun y hy => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).ne.symm,(mem_inter.mp hy).2⟩)
    rw [card_erase_of_mem hz,tc] at h; exact h
  have sumT := sum_le_sum row
  rw [sum_const,Nat.nsmul_eq_mul,tc] at sumT
  have vol := volume_union G U T sep
  rw [split,independent_zero G U iu,sum_eq_zero cross] at vol
  omega

/-- At 86 edges, a degree-nine root with at most two high vertices admits a
seventeen-edge deletion cut if the residual off the high vertices and its
neighbourhood has at most nineteen edges. -/
theorem cut_at_nineteen (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2) (a : V) (da : G.degree a=9)
    (sparse : let A := univ.filter fun x => G.degree x=9
              let B := (G.neighborFinset a)ᶜ\A
              (G.induce (B : Set V)).edgeFinset.card≤19) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let S := G.neighborFinset a
  let B := Sᶜ\A
  let M := mask G S
  let X := Sᶜ.filter fun x => (M x).card=5
  let L := Sᶜ.filter fun x => (M x).card=3
  let Q := B\X
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈Sᶜ,δ x
  let R := mask G Q
  let E (x : V) := S\M x
  let C (x : V) := X.filter fun z => M z=M x
  obtain ⟨two,twins,_,range,fives,_,_,_⟩ := TwoHigh86.twin_profile G sat order mass cap few bad a da
  change A.card=2 at two
  change ∀ z∈A,G.neighborFinset z=S at twins
  change X.card=4+d+L.card at fives
  obtain ⟨bc,edges,_⟩ := TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da
  change B.card=11 at bc
  change (G.induce (B : Set V)).edgeFinset.card+d=20 at edges
  change (G.induce (B : Set V)).edgeFinset.card≤19 at sparse
  have short := (SixAttachments86.five_attachment_bound G sat order mass cap few bad a da).2
  change d+L.card≤1 at short
  have dt : d=1 := by omega
  have lc : L=∅ := card_eq_zero.mp (by omega)
  have xc : X.card=5 := by omega
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ms (x : V) : M x⊆S := inter_subset_right
  have xf {x} (hx : x∈X) : (M x).card=5 := (mem_filter.mp hx).2
  have xb : X⊆B := by
    intro x hx; refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro ax; have h := xf hx; simp [M,mask,twins x ax,nine] at h
  have split : X∪Q=B := union_sdiff_of_subset xb
  have dis : Disjoint X Q := disjoint_left.mpr fun _ x q => (mem_sdiff.mp q).2 x
  have qc : Q.card=6 := by rw [show Q=B\X from rfl,card_sdiff_of_subset xb,bc,xc]
  have four {y} (hy : y∈Q) : (M y).card=4 := by
    obtain ⟨yb,nx⟩ := mem_sdiff.mp hy
    obtain ⟨oy,na⟩ := mem_sdiff.mp yb
    obtain ⟨lo,hi⟩ := range y oy na
    change 3≤(M y).card at lo; change (M y).card≤5 at hi
    have ne3 : (M y).card≠3 := fun e => notMem_empty y (lc ▸ (mem_filter.mpr ⟨oy,e⟩ : y∈L))
    have ne5 : (M y).card≠5 := fun e => nx (mem_filter.mpr ⟨oy,e⟩)
    omega
  have ix : Independent G X := by
    intro x hx z hz adj
    have h := card_le_card (union_subset (ms x) (ms z))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S adj),xf hx,xf hz,nine] at h
    omega
  have ec {x} (hx : x∈X) : (E x).card=4 := by rw [show E x=S\M x from rfl,card_sdiff_of_subset (ms x),nine,xf hx]
  have comp {x y} (hx : x∈X) (hy : y∈Q) (xy : G.Adj x y) : M y=E x := by
    apply eq_of_subset_of_card_le (fun z zm => mem_sdiff.mpr ⟨ms y zm,fun h => disjoint_left.mp (mask_disjoint G sat.prop S xy) h zm⟩)
    rw [ec hx,four hy]
  have shared {x w y} (hx : x∈X) (hw : w∈X) (yr : y∈R x) (wr : y∈R w) : M x=M w := by
    have yq := (mem_inter.mp yr).2
    have eq := (comp hx yq ((G.mem_neighborFinset _ _).mp (mem_inter.mp yr).1)).symm.trans
      (comp hw yq ((G.mem_neighborFinset _ _).mp (mem_inter.mp wr).1))
    have hh := congrArg (fun T => S\T) eq
    simpa [E,sdiff_sdiff_self_left,inter_eq_right.mpr (ms x),inter_eq_right.mpr (ms w)] using hh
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
  have outside : X⊆Sᶜ := xb.trans sdiff_subset
  have stock : (∑ x∈X,δ x)≤d := sum_le_sum_of_subset outside
  have full (x) (hx : x∈X) (h : δ x=0) : (R x).card=3 := by simpa [R,h] using degX x hx
  have ir (x) : Independent G (R x) := fun y hy z hz =>
    neighbor_independent G sat.prop x y z (mem_inter.mp hy).1 (mem_inter.mp hz).1
  have rq (x) : R x⊆Q := inter_subset_right
  have volume : (∑ y∈Q,(R y).card)=8+2*(∑ x∈X,δ x) := by
    have vv := volume_union G X Q dis
    rw [split,independent_zero G X ix,←internal_sum G X Q] at vv
    have vol := FiveHighParts.induced_volume G B
    change (∑ y∈B,(mask G B y).card)=2*(G.induce (B : Set V)).edgeFinset.card at vol
    have sumX := sum_congr (s₁:=X) rfl degX
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,xc] at sumX
    change (∑ y∈Q,(mask G Q y).card)=_; omega
  have volLo : 8≤∑ y∈Q,(mask G Q y).card := by change 8≤∑ y∈Q,(R y).card; omega
  have volHi : (∑ y∈Q,(mask G Q y).card)≤10 := by change (∑ y∈Q,(R y).card)≤10; omega
  have small (I : Finset V) (ii : Independent G I) : I.card≤9 := by
    have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
    change (∑ x,δ x)=A.card+4 at total
    have bd := sum_le_sum_of_subset (f:=δ) (subset_univ I)
    have floor := sum_le_sum (s:=I) fun y _ => show 8≤G.degree y+δ y by dsimp [δ]; omega
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
    have eq := independent_identity G I ii
    have no : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
    omega
  have extended (x) (hx : x∈X) (Z : Finset V) (zq : Z⊆Q) (iz : Independent G Z)
      (avoid : ∀ z∈Z,Disjoint (M z) (E x)) : (C x).card+4+Z.card≤9 := by
    have cs : C x⊆X := filter_subset _ _
    have es : E x⊆S := sdiff_subset
    have blocks : Independent G (C x∪E x) := by
      apply join_independent G (fun u hu v hv => ix u (cs hu) v (cs hv))
        (fun u hu v hv => neighbor_independent G sat.prop a u v (es hu) (es hv))
      intro w hw s hs adj
      have m : s∈M w := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,es hs⟩
      exact (mem_sdiff.mp hs).2 ((mem_filter.mp hw).2 ▸ m)
    have joint : Independent G ((C x∪E x)∪Z) := by
      apply join_independent G blocks iz
      intro w hw z hz adj
      rcases mem_union.mp hw with hc|he
      · have eq := comp (cs hc) (zq hz) adj
        change M z=S\M w at eq
        rw [(mem_filter.mp hc).2] at eq
        have dd := avoid z hz
        change M z=E x at eq
        rw [eq,disjoint_self] at dd
        have cardinal := ec hx
        simp [dd] at cardinal
      · exact disjoint_left.mp (avoid z hz) (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,es he⟩) he
    have ce : Disjoint (C x) (E x) := disjoint_left.mpr fun _ h e => (mem_compl.mp (outside (cs h))) (es e)
    have zd : Disjoint (C x∪E x) Z := by
      apply Finset.disjoint_left.mpr; intro y hy zy
      rcases mem_union.mp hy with cy|ey
      · exact disjoint_left.mp dis (cs cy) (zq zy)
      · exact (mem_compl.mp (mem_sdiff.mp (mem_sdiff.mp (zq zy)).1).1) (es ey)
    have b := small _ joint
    rwa [card_union_of_disjoint zd,card_union_of_disjoint ce,ec hx] at b
  have witness (x) (hx : x∈X) (dx : δ x=0) : ∃ z∈Q\R x,Disjoint (M z) (E x) := by
    obtain ⟨y,hy,z,hz,adj⟩ := edge_at_triple G qc (rq x) (full x hx dx) volLo (ir x)
    have eq := comp hx (rq x hy) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    exact ⟨z,hz,eq ▸ mask_disjoint G sat.prop S adj.symm⟩
  obtain ⟨b,bx,db⟩ : ∃ b∈X,δ b=0 := by
    by_contra! h
    have low := sum_le_sum (s:=X) fun x hx => show 1≤δ x by have := h x hx; omega
    rw [sum_const,Nat.nsmul_eq_mul,xc] at low; omega
  by_cases other : ∃ w∈X,δ w=0 ∧ M w≠M b
  · obtain ⟨w,wx,dw,wb⟩ := other
    have rd : Disjoint (R w) (R b) := disjoint_left.mpr fun _ u v => wb (shared wx bx u v)
    have cover : R w∪R b=Q := by
      apply eq_of_subset_of_card_le (union_subset (rq w) (rq b))
      rw [card_union_of_disjoint rd,full w wx dw,full b bx db,qc]
    have classBound (v u) (vx : v∈X) (ux : u∈X) (dv : δ v=0) (du : δ u=0)
        (cov : R v∪R u=Q) : (C v).card≤2 := by
      obtain ⟨z,hz,avoid⟩ := witness v vx dv
      have zm := (mem_sdiff.mp hz).1
      rw [←cov] at zm
      have zu := (mem_union.mp zm).resolve_left (mem_sdiff.mp hz).2
      have constant (t) (rt : t∈R u) : M t=E u := comp ux (rq u rt) ((G.mem_neighborFinset _ _).mp (mem_inter.mp rt).1)
      rw [constant z zu] at avoid
      have h := extended v vx (R u) (rq u) (ir u) (fun t ht => constant t ht ▸ avoid)
      rw [full u ux du] at h; omega
    have cw := classBound w b wx bx dw db cover
    have cb := classBound b w bx wx db dw (by rwa [union_comm])
    have incl : X⊆C w∪C b := by
      intro x hx
      have dx := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) hx
      have n := degX x hx
      obtain ⟨y,yr⟩ := card_pos.mp (show 0<(R x).card by change 0<(mask G Q x).card; omega)
      have yq := rq x yr
      rw [←cover] at yq
      rcases mem_union.mp yq with yw|yb
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,shared hx wx yr yw⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,shared hx bx yr yb⟩)
    have := card_le_card incl
    have := card_union_le (C w) (C b)
    omega
  · push Not at other
    obtain ⟨z,hz,avoid⟩ := witness b bx db
    have cb := extended b bx {z} (singleton_subset_iff.mpr (mem_sdiff.mp hz).1)
      (fun u hu v hv => by simpa only [mem_singleton.mp hu,mem_singleton.mp hv] using G.loopless.irrefl z)
      (fun t ht => mem_singleton.mp ht ▸ avoid)
    rw [card_singleton] at cb
    obtain ⟨w,wx,ne⟩ : ∃ w∈X,M w≠M b := by
      by_contra! eq
      have same : C b=X := filter_true_of_mem eq
      rw [same,xc] at cb; omega
    have dw : δ w=1 := by
      have up := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) wx
      have := other w wx; by_contra! h; apply ne; apply this; omega
    have unique (v) (ov : v∈Sᶜ) (vw : v≠w) : δ v=0 := by
      have val := sum_le_sum_of_subset (f:=δ) (insert_subset ov (singleton_subset_iff.mpr (outside wx)) : ({v,w}:Finset V)⊆Sᶜ)
      rw [sum_pair vw,dw] at val; change _≤d at val; omega
    have rr := degX w wx
    change (R w).card+δ w=3 at rr
    have rc : (R w).card=2 := by omega
    have ydeg (y) (hy : y∈R w) : 3≤(R y).card := by
      have yq := rq w hy
      have yb := (mem_sdiff.mp yq).1
      have yw : y≠w := fun e => (mem_sdiff.mp yq).2 (e ▸ wx)
      have dy := unique y (mem_sdiff.mp yb).1 yw
      have h := degB y yb
      change (M y).card+(mask G X y).card+(R y).card+δ y=8 at h
      rw [four yq,dy] at h
      have incl : mask G X y⊆{w} := by
        intro u m
        have ux := (mem_inter.mp m).2
        by_contra no
        have uw : u≠w := fun e => no (mem_singleton.mpr e)
        have eq := other u ux (unique u (outside ux) uw)
        have yu : y∈R u := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,yq⟩
        exact ne ((shared wx ux hy yu).trans eq)
      have atMost := card_le_card incl
      rw [card_singleton] at atMost; omega
    have lower := sum_le_sum ydeg
    rw [sum_const,Nat.nsmul_eq_mul,rc] at lower
    have lim := SixAttachments86.independent_incidence G (R w) Q (rq w) (ir w)
    change 2*(∑ y∈R w,(R y).card)≤∑ y∈Q,(R y).card at lim
    change (∑ y∈Q,(R y).card)≤10 at volHi
    omega

#print axioms cut_at_nineteen
/-- The remaining residual has twenty edges. Every residual vertex has total degree
eight, so its internal degree is eight minus its number of neighbours in S. -/
theorem twenty_edge_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let B := Sᶜ\A
    let degB (x : V) := (G.neighborFinset x∩B).card
    let counts (j : ℕ) := (B.filter fun x => degB x=j).card
    (G.induce (B : Set V)).edgeFinset.card=20 ∧
      (∀ x∈B,G.degree x=8 ∧ degB x+(G.neighborFinset x∩S).card=8) ∧
      ((counts 3=4 ∧ counts 4=7 ∧ counts 5=0) ∨ (counts 3=5 ∧ counts 4=5 ∧ counts 5=1)) := by
  classical
  intro A S B degB counts
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈Sᶜ,δ x
  let L := Sᶜ.filter fun x => (mask G S x).card=3
  let X := Sᶜ.filter fun x => (mask G S x).card=5
  have e := (TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da)
  obtain ⟨bc,edges,_⟩ := e
  change B.card=11 at bc
  change (G.induce (B : Set V)).edgeFinset.card+d=20 at edges
  have more : ¬(G.induce (B : Set V)).edgeFinset.card≤19 :=
    fun h => bad (cut_at_nineteen G sat order mass cap few a da h)
  have zero : d=0 := by omega
  obtain ⟨_,twins,_,range,fives,_,_,_⟩ := TwoHigh86.twin_profile G sat order mass cap few bad a da
  change ∀ z∈A,G.neighborFinset z=S at twins
  change X.card=4+d+L.card at fives
  have short := (SixAttachments86.five_attachment_bound G sat order mass cap few bad a da).2
  change d+L.card≤1 at short
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have reg (x) (hx : x∈B) : G.degree x=8 := by
    have b : δ x≤d := single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hx).1
    have ne : G.degree x≠9 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap x
    dsimp only [δ] at b; omega
  have balance (x) (hx : x∈B) : degB x+(mask G S x).card=8 := by
    have eq : G.neighborFinset x\S=G.neighborFinset x∩B := by
      ext y; constructor
      · intro h
        obtain ⟨ny,sy⟩ := mem_sdiff.mp h
        refine mem_inter.mpr ⟨ny,mem_sdiff.mpr ⟨mem_compl.mpr sy,?_⟩⟩
        intro ay
        exact (mem_compl.mp (mem_sdiff.mp hx).1) (twins y ay ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ny).symm)
      · exact fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,mem_compl.mp (mem_sdiff.mp (mem_inter.mp h).2).1⟩
    have n := card_sdiff_add_card_inter (G.neighborFinset x) S
    rwa [eq,G.card_neighborFinset_eq_degree,reg x hx] at n
  have convert (j k : ℕ) (sum : j+k=8) (low : k<9) :
      B.filter (fun x => degB x=j)=Sᶜ.filter (fun x => (mask G S x).card=k) := by
    ext x; constructor
    · intro h
      obtain ⟨xb,v⟩ := mem_filter.mp h
      have u := balance x xb
      exact mem_filter.mpr ⟨(mem_sdiff.mp xb).1,by omega⟩
    · intro h
      obtain ⟨out,v⟩ := mem_filter.mp h
      have xb : x∈B := mem_sdiff.mpr ⟨out,fun ax => by
        have h9 : (mask G S x).card=9 := by simp [mask,twins x ax,nine]
        omega⟩
      have u := balance x xb
      exact mem_filter.mpr ⟨xb,by omega⟩
  have c3 : counts 3=X.card := congrArg Finset.card (convert 3 5 rfl (by decide))
  have c5 : counts 5=L.card := congrArg Finset.card (convert 5 3 rfl (by decide))
  have tally (x) (hx : x∈B) : (if degB x=3 then 1 else 0)+(if degB x=4 then 1 else 0)+(if degB x=5 then 1 else 0)=(1:ℕ) := by
    have h := balance x hx
    have ⟨lo,hi⟩ := range x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    change 3≤(mask G S x).card at lo; change (mask G S x).card≤5 at hi
    rcases (show degB x=3 ∨ degB x=4 ∨ degB x=5 by omega) with q|q|q <;> simp [q]
  have total := sum_congr (s₁:=B) rfl tally
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  change counts 3+counts 4+counts 5=B.card at total
  exact ⟨by omega,fun x hx => ⟨reg x hx,balance x hx⟩,by omega⟩

#print axioms twenty_edge_profile
end Erdos23AdjacentNine.NineteenResidual86
