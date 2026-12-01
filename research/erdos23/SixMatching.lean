import BicliqueIsolates

/-! Saturated three-edge matchings at residual deficit zero. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint mono Independent neighbor_independent residual_edge_frame from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem bool_phase (a b c d : Bool) (h : a≠b) (k : c≠d) : a=c ↔ b=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Two proper colorings agree everywhere or nowhere on this six-vertex
-- support. The neighbors of either end of a matched edge occupy at least
-- four vertices in the same component, so two components cannot fit.
private theorem phase_rigid (ht : G.CliqueFree 3) (S : Finset V) (sc : S.card≤7)
    (wide : ∀ i∈S,∃ j∈S,G.Adj i j ∧ 4≤(mask G S i).card+(mask G S j).card)
    (p q : V → Bool)
    (pp : ∀ i∈S,∀ j∈S,G.Adj i j → p i≠p j)
    (pq : ∀ i∈S,∀ j∈S,G.Adj i j → q i≠q j) :
    ∀ i∈S,∀ j∈S,(p i=q i ↔ p j=q j) := by
  classical
  let A := S.filter (fun i => p i=q i)
  have step (i) (im : i∈S) (j) (jm : j∈S) (ij : G.Adj i j) : p i=q i ↔ p j=q j := by
    exact bool_phase _ _ _ _ (pp i im j jm ij) (pq i im j jm ij)
  have size (T : Finset V) (tSub : T⊆S) (non : T.Nonempty)
      (closed : ∀ i∈T,∀ j∈S,G.Adj i j → j∈T) : 4≤T.card := by
    obtain ⟨i,im⟩ := non
    obtain ⟨j,jm,ij,large⟩ := wide i (tSub im)
    have jt := closed i im j jm ij
    have row (x) (xm : x∈T) : mask G S x⊆T := fun y ym => closed x xm y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have k := card_le_card (union_subset (row i im) (row j jt))
    rw [card_union_of_disjoint (mask_disjoint G ht S ij)] at k
    exact large.trans k
  have impossible (i) (im : i∈S) (pi : p i=q i) (j) (jm : j∈S) (pj : p j≠q j) : False := by
    have a := size A (filter_subset ..) ⟨i,mem_filter.mpr ⟨im,pi⟩⟩ (fun x xm y ym xy =>
      mem_filter.mpr ⟨ym,(step x (mem_filter.mp xm).1 y ym xy).mp (mem_filter.mp xm).2⟩)
    have b := size (S\A) sdiff_subset ⟨j,mem_sdiff.mpr ⟨jm,fun m => pj (mem_filter.mp m).2⟩⟩
      (fun x xm y ym xy => mem_sdiff.mpr ⟨ym,fun m => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,
        (step x (mem_sdiff.mp xm).1 y ym xy).mpr (mem_filter.mp m).2⟩)⟩)
    have total := card_sdiff_add_card_eq_card (filter_subset (fun i => p i=q i) S)
    change (S\A).card+A.card=S.card at total
    omega
  intro i im j jm
  exact ⟨fun hi => by_contra (impossible i im hi j jm),fun hj => by_contra (impossible j jm hj i im)⟩

-- Equality in the matching budget partitions C at each matched edge.
private theorem matching_geometry (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=0 →
    ∀ M : Finset (Finset V), M.card=3 →
    (∀ e∈M,∃ i∈F,∃ j∈F,G.Adj i j ∧ e={i,j}) →
    (∀ e∈M,∀ f∈M,e≠f → Disjoint e f) →
    let S := M.biUnion id
    S⊆F ∧ S.card=6 ∧
    (∀ i∈S,∃ j∈S,G.Adj i j ∧ 4≤(mask G S i).card+(mask G S j).card ∧
      ∀ x∈C,(G.Adj x i ↔ ¬G.Adj x j)) ∧
    (∀ x∈C,(mask G S x).card=3) := by
  classical
  intro F C size d0 M mc pairs apart S
  let J := mask G F
  let W := mask G C
  have frame := residual_edge_frame G ht order cap uv du dv
  have cc : C.card=12 := frame.2.1
  have full (i) (im : i∈F) : G.degree i=8 := by have h := (sum_eq_zero_iff.mp d0) i im; have := cap i; omega
  have sub (e) (em : e∈M) : e⊆F := by
    obtain ⟨i,im,j,jm,_,rfl⟩ := pairs e em; exact insert_subset im (singleton_subset_iff.mpr jm)
  have ss : S⊆F := by intro i im; obtain ⟨e,em,ie⟩ := mem_biUnion.mp im; exact sub e em ie
  have dis : (M : Set (Finset V)).PairwiseDisjoint id := fun e em f fm ne => apart e em f fm ne
  have sc : S.card=6 := by
    have each (e) (em : e∈M) : e.card=2 := by obtain ⟨i,_,j,_,ij,rfl⟩ := pairs e em; exact card_pair ij.ne
    change (M.biUnion id).card=6
    rw [card_biUnion dis]; simp only [id_eq]; rw [sum_congr rfl each,sum_const,mc]; decide
  have vol : (∑ i∈F,(J i).card)=12 := by
    have h := FiveHighParts.induced_volume G F; rw [size] at h; exact h
  let load (e : Finset V) := ∑ i∈e,(J i).card
  have lb (e) (em : e∈M) : 4≤load e := by
    obtain ⟨i,im,j,jm,ij,rfl⟩ := pairs e em
    have k := frame.2.2.2.2 i im j jm ij
    change 4≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) at k
    rw [full i im,full j jm] at k
    unfold load; rw [sum_pair ij.ne]; omega
  have eqSum : (∑ e∈M,load e)=∑ i∈S,(J i).card := (sum_biUnion dis).symm
  have upper := sum_le_sum_of_subset (f:=fun i => (J i).card) ss
  have lower := sum_le_sum (s:=M) lb
  rw [sum_const,Nat.nsmul_eq_mul,mc,eqSum] at lower
  rw [vol] at upper
  have all : (∑ i∈S,(J i).card)=12 := by omega
  have tight (e) (em : e∈M) : load e=4 := by
    by_contra ne
    have hi := lb e em
    have rem := sum_le_sum (s:=M.erase e) (fun f fm => lb f (mem_erase.mp fm).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem em,mc] at rem
    have k := sum_erase_add (s:=M) load em
    rw [eqSum,all] at k; omega
  have outside : (∑ i∈F\S,(J i).card)=0 := by
    have k := sum_sdiff ss (f:=fun i => (J i).card); rw [all,vol] at k; omega
  have restrict (i) (im : i∈F) : mask G S i=J i := by
    apply Subset.antisymm (inter_subset_inter_left ss) _
    intro j jm
    refine mem_inter.mpr ⟨(mem_inter.mp jm).1,?_⟩
    by_contra no
    have z := (sum_eq_zero_iff.mp outside) j (mem_sdiff.mpr ⟨(mem_inter.mp jm).2,no⟩)
    have ji := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm
    exact (notMem_empty i) ((card_eq_zero.mp z) ▸ (mem_inter.mpr ⟨ji,im⟩ : i∈J j))
  have cover (e) (em : e∈M) : ∃ i∈S,∃ j∈S,G.Adj i j ∧ e={i,j} ∧
      4≤(mask G S i).card+(mask G S j).card ∧
      ∀ x∈C,(G.Adj x i ↔ ¬G.Adj x j) := by
    obtain ⟨i,im,j,jm,ij,rfl⟩ := pairs e em
    have k := tight _ em
    change (∑ z∈({i,j}:Finset V),(J z).card)=4 at k; rw [sum_pair ij.ne] at k
    have wi (z) (zm : z∈F) : (W z).card+(J z).card=8 := by
      have q := frame.2.2.2.1 z zm
      change (W z).card+((J z).card+(8-G.degree z))=8 at q; rw [full z zm] at q; omega
    have wi' := wi i im; have wj := wi j jm
    have dw : Disjoint (W i) (W j) := mask_disjoint G ht C ij
    have allC : W i∪W j=C := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
      (by rw [card_union_of_disjoint dw,cc]; omega)
    have es (z) (zm : z∈({i,j}:Finset V)) : z∈S := mem_biUnion.mpr ⟨_,em,zm⟩
    refine ⟨i,es i (mem_insert_self _ _),j,es j (mem_insert_of_mem (mem_singleton_self _)),ij,rfl,?_,?_⟩
    · rw [restrict i im,restrict j jm]; omega
    intro x xc
    have alt := mem_union.mp (allC.symm ▸ xc)
    constructor
    · exact fun xi xj => neighbor_independent G ht x i j ((G.mem_neighborFinset _ _).mpr xi) ((G.mem_neighborFinset _ _).mpr xj) ij
    · intro no
      rcases alt with h|h
      · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
      · exact False.elim (no ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm)
  refine ⟨ss,sc,?_,?_⟩
  · intro z zm
    obtain ⟨e,em,ze⟩ := mem_biUnion.mp zm
    obtain ⟨i,im,j,jm,ij,he,lb',flip⟩ := cover e em
    rcases mem_insert.mp (he ▸ ze : z∈({i,j}:Finset V)) with h|h
    · exact h ▸ ⟨j,jm,ij,lb',flip⟩
    · have zj := mem_singleton.mp h
      subst z
      exact ⟨i,im,ij.symm,by omega,fun x xc => by have k := flip x xc; tauto⟩
  · intro x xc
    have row (e) (em : e∈M) : (mask G e x).card=1 := by
      obtain ⟨i,_,j,_,_,rfl,_,flip⟩ := cover e em
      by_cases xi : G.Adj x i
      · have xj := (flip x xc).mp xi
        have eq : mask G {i,j} x={i} := by ext z; simp [mask]; grind [G.adj_comm]
        rw [eq,card_singleton]
      · have xj : G.Adj x j := by have k := flip x xc; tauto
        have eq : mask G {i,j} x={j} := by ext z; simp [mask]; grind [G.adj_comm]
        rw [eq,card_singleton]
    have eq : mask G S x=M.biUnion (fun e => mask G e x) := by
      ext z; simp only [mask,mem_inter,S,mem_biUnion,id_eq]; tauto
    have sep : (M:Set (Finset V)).PairwiseDisjoint (fun e => mask G e x) :=
      fun e em f fm ne => (apart e em f fm ne).mono inter_subset_right inter_subset_right
    rw [eq,card_biUnion sep,sum_congr rfl row,sum_const,mc]; decide

-- Each non-isolated central vertex sees one side of the same bipartition
-- of the six endpoints. Extend that coloring in the opposite color.
private theorem color_support (ht : G.CliqueFree 3) (C S : Finset V) (apart : Disjoint C S) (sc : S.card=6)
    (mate : ∀ i∈S,∃ j∈S,G.Adj i j ∧ 4≤(mask G S i).card+(mask G S j).card ∧
      ∀ x∈C,(G.Adj x i ↔ ¬G.Adj x j)) :
    let P := C.filter (fun x => (mask G C x).Nonempty)
    P.Nonempty → ∃ c : V → Bool,lossOn G (S∪P) c=0 := by
  classical
  intro P non
  let color (x i : V) := decide (G.Adj x i)
  have opposite (x) (xc : x∈C) (y) (yc : y∈C) (xy : G.Adj x y) (i) (im : i∈S) :
      G.Adj x i ↔ ¬G.Adj y i := by
    obtain ⟨j,_,_,_,flip⟩ := mate i im
    have notBoth (v) (xv : G.Adj x v) (yv : G.Adj y v) : False := neighbor_independent G ht v x y
      ((G.mem_neighborFinset _ _).mpr xv.symm) ((G.mem_neighborFinset _ _).mpr yv.symm) xy
    refine ⟨notBoth i,?_⟩
    intro ny
    by_contra nx
    have h := flip x xc; have k := flip y yc
    exact notBoth j (by tauto) (by tauto)
  have proper (x) (xp : x∈P) (i) (im : i∈S) (j) (jm : j∈S) (ij : G.Adj i j) : color x i≠color x j := by
    obtain ⟨xc,y,ym⟩ := mem_filter.mp xp
    have yc := (mem_inter.mp ym).2
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have ni := opposite x xc y yc xy i im
    have nj := opposite x xc y yc xy j jm
    have h (v) (vi : G.Adj v i) (vj : G.Adj v j) := neighbor_independent G ht v i j
      ((G.mem_neighborFinset _ _).mpr vi) ((G.mem_neighborFinset _ _).mpr vj) ij
    by_cases xi : G.Adj x i
    · have xj : ¬G.Adj x j := h x xi
      simp [color,xi,xj]
    · have yi : G.Adj y i := by tauto
      have yj := fun e => h y yi e
      have xj := nj.mpr yj
      simp [color,xi,xj]
  obtain ⟨r,rp⟩ := non
  obtain ⟨i0,i0s⟩ := card_pos.mp (show 0<S.card by omega)
  let tint (x : V) := !(decide (color x i0=color r i0))
  let c (x : V) := if x∈S then color r x else tint x
  have xs (x) (xm : x∈P) : x∉S := Finset.disjoint_left.mp apart (mem_filter.mp xm).1
  have wide (i) (im : i∈S) : ∃ j∈S,G.Adj i j ∧ 4≤(mask G S i).card+(mask G S j).card := by
    obtain ⟨j,jm,ij,n,_⟩ := mate i im
    exact (show ∃ j∈S,G.Adj i j ∧ 4≤(mask G S i).card+(mask G S j).card from ⟨j,jm,ij,n⟩)
  have cross (x) (xp : x∈P) (i) (im : i∈S) (xi : G.Adj x i) : c x≠c i := by
    have phase := phase_rigid G ht S (by omega) wide (color x) (color r) (proper x xp) (proper r rp) i0 i0s i im
    have seen : color x i=true := by simp [color,xi]
    rw [seen] at phase
    simp only [c,if_neg (xs x xp),if_pos im,tint]
    by_cases eq : color x i0=color r i0
    · rw [(phase.mp eq).symm]; simp [eq]
    · have g : color r i=false := by cases h : color r i <;> simp_all
      simp [eq,g]
  have same (x) (xp : x∈P) (y) (yp : y∈P) (xy : G.Adj x y) : c x≠c y := by
    have k := opposite x (mem_filter.mp xp).1 y (mem_filter.mp yp).1 xy i0 i0s
    have ne : color x i0≠color y i0 := by
      by_cases x0 : G.Adj x i0
      · simp [color,x0,k.mp x0]
      · have y0 : G.Adj y i0 := by tauto
        simp [color,x0,y0]
    simp only [c,if_neg (xs x xp),if_neg (xs y yp),tint]
    generalize color x i0=a at ne ⊢
    generalize color y i0=b at ne ⊢
    generalize color r i0=d
    cases a <;> cases b <;> cases d <;> simp_all
  have good (x) (xm : x∈S∪P) (y) (ym : y∈S∪P) (xy : G.Adj x y) : c x≠c y := by
    rcases mem_union.mp xm with a|a <;> rcases mem_union.mp ym with b|b
    · simpa only [c,if_pos a,if_pos b] using proper r rp x a y b xy
    · exact (cross y b x a xy.symm).symm
    · exact cross x a y b xy
    · exact same x a y b xy
  refine ⟨c,sum_eq_zero (fun x xm => sum_eq_zero (fun y ym => ?_))⟩
  exact if_neg (fun h => good x xm y ym h.1 h.2)

/-- If the eight residual vertices are full and support six edges, a
three-edge matching already forces the seventeen-edge bound. -/
theorem adjacent_sevens_six_full_matching_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=0 →
    ∀ M : Finset (Finset V), 3≤M.card →
    (∀ e∈M,∃ i∈F,∃ j∈F,G.Adj i j ∧ e={i,j}) →
    (∀ e∈M,∀ f∈M,e≠f → Disjoint e f) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size d0 M mc pairs dis
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq mc
  let S := L.biUnion id
  let R : Finset V := {u,v}
  let C := (G.neighborFinset u∪G.neighborFinset v)\R
  let P := C.filter (fun x => (mask G C x).Nonempty)
  let H := C\P
  let Z := F\S
  have frame := residual_edge_frame G ht order cap uv du dv
  have ⟨ss,sc,mate,three⟩ := matching_geometry G ht order cap uv du dv size d0 L lc
    (fun e em => pairs e (ls em)) (fun e em f fm => dis e (ls em) f (ls fm))
  change S⊆F at ss
  change S.card=6 at sc
  change ∀ x∈C,(mask G S x).card=3 at three
  have fc : F.card=8 := frame.1
  have cc : C.card=12 := frame.2.1
  have zc : Z.card=2 := by change (F\S).card=2; rw [card_sdiff_of_subset ss,fc,sc]
  have rSub : R⊆G.neighborFinset u∪G.neighborFinset v := insert_subset
    (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have cf : Disjoint C F := Finset.disjoint_left.mpr (fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1)
  have cr : Disjoint R C := Finset.disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have rank (x) (xm : x∈H) : G.degree x≤6 := by
    obtain ⟨xc,nx⟩ := mem_sdiff.mp xm
    have zero : (mask G C x).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun i im => nx (mem_filter.mpr ⟨xc,⟨i,im⟩⟩)))
    have h := central_row G ht uv x xc
    change 1+(mask G C x).card+(mask G F x).card=G.degree x at h
    have extra := mask_add G x Z S (show Disjoint Z S from sdiff_disjoint)
    rw [show Z∪S=F from sdiff_union_of_subset ss,three x xc] at extra
    have bound : (mask G Z x).card≤Z.card := card_le_card inter_subset_right
    omega
  let deficit (x : V) := 8-G.degree x
  have allD : (∑ i,deficit i)=4 := by
    have h := sum_congr (s₁:=(univ : Finset V)) rfl (fun i _ => show deficit i+G.degree i=8 from Nat.sub_add_cancel (cap i))
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at h; omega
  have hs : H⊆C := sdiff_subset
  have hc : H.card≤1 := by
    have k := sum_le_sum (s:=H) (fun x xm => show 2≤deficit x from by have := rank x xm; dsimp [deficit]; omega)
    have sub := sum_le_sum_of_subset (f:=deficit) (subset_univ (R∪H))
    rw [sum_union (cr.mono_right hs),show (∑ i∈R,deficit i)=2 by change (∑ i∈({u,v}:Finset V),(8-G.degree i))=2; rw [sum_pair uv.ne,du,dv],allD] at sub
    rw [sum_const,Nat.nsmul_eq_mul] at k; omega
  have ps : P⊆C := filter_subset ..
  have non : P.Nonempty := by
    have h := card_sdiff_add_card_eq_card ps
    change H.card+P.card=C.card at h
    exact card_pos.mp (by omega)
  obtain ⟨c,good⟩ := color_support G ht C S (cf.mono_right ss) sc mate non
  let rest := (R∪Z)∪H
  have total : (S∪P)∪rest=univ := by
    have k : (G.neighborFinset u∪G.neighborFinset v)∪F=univ := union_compl _
    have rwc : R∪C=G.neighborFinset u∪G.neighborFinset v := union_sdiff_of_subset rSub
    rw [←rwc,←show H∪P=C from sdiff_union_of_subset ps,←show Z∪S=F from sdiff_union_of_subset ss] at k
    change (S∪P)∪((R∪Z)∪H)=univ
    convert k using 1
    ac_rfl
  have rf : Disjoint R F := (show Disjoint (G.neighborFinset u∪G.neighborFinset v) F from disjoint_compl_right).mono_left rSub
  have zf : Z⊆F := sdiff_subset
  have split : Disjoint (S∪P) rest := by
    change Disjoint (S∪P) ((R∪Z)∪H)
    apply disjoint_union_left.mpr
    exact ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨rf.symm.mono_left ss,sdiff_disjoint.symm⟩,cf.symm.mono ss hs⟩,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨cr.symm.mono_left ps,cf.mono ps zf⟩,sdiff_disjoint.symm⟩⟩
  obtain ⟨c',k⟩ := extend_cut G (S∪P) rest c split
  change lossOn G ((S∪P)∪rest) c'≤lossOn G (S∪P) c+_ at k
  rw [total,good,zero_add] at k
  let cost (x : V) := 2*(G.degree x/2)
  have ch := sum_le_sum (s:=H) (fun x xm => show cost x≤6 by have := rank x xm; dsimp [cost]; omega)
  have cz := sum_le_sum (s:=Z) (fun x _ => show cost x≤8 by have := cap x; dsimp [cost]; omega)
  have rc : (∑ x∈R,cost x)=12 := by change (∑ x∈({u,v}:Finset V),2*(G.degree x/2))=12; rw [sum_pair uv.ne,du,dv]
  change lossOn G univ c'≤∑ x∈(R∪Z)∪H,cost x at k
  rw [sum_union (disjoint_union_left.mpr ⟨cr.mono_right hs,cf.symm.mono zf hs⟩),sum_union (rf.mono_right zf),rc] at k
  rw [sum_const,Nat.nsmul_eq_mul] at ch cz
  exact ⟨c',by omega⟩

#print axioms adjacent_sevens_six_full_matching_cut_86

open private general_cut shift_into from AdjacentNine
open private one_central_root from FiveHub
open private remove_vertex_volume from SixHub

-- Put the seven other residual vertices and both roots on the same side.
-- Also put the central neighbors of the hub on that side. They are
-- independent and cannot see any of the hub's residual neighbors.
private theorem high_hub_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ s∈F,7≤G.degree s →
    5≤(G.neighborFinset s∩F).card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size s sf ds large
  let R : Finset V := {u,v}
  let C := (G.neighborFinset u∪G.neighborFinset v)\R
  let D := F.erase s
  let J := mask G F s
  let Q := mask G C s
  let k := J.card
  let δ (x : V) := 8-G.degree x
  let S := D∪R
  change 5≤k at large
  have frame := residual_edge_frame G ht order cap uv du dv
  have fc : F.card=8 := frame.1
  have dc : D.card=7 := by change (F.erase s).card=7; rw [card_erase_of_mem sf,fc]
  have qrow := frame.2.2.2.1 s sf
  change Q.card+(k+δ s)=8 at qrow
  have qs : Q⊆C := inter_subset_right
  have ds' : D⊆F := erase_subset ..
  have rs : R⊆G.neighborFinset u∪G.neighborFinset v := insert_subset
    (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm)) (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have rf : Disjoint R F := (show Disjoint (G.neighborFinset u∪G.neighborFinset v) F from disjoint_compl_right).mono_left rs
  have cf : Disjoint C F := Finset.disjoint_left.mpr fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1
  have rc : Disjoint R C := Finset.disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have sq : Disjoint S Q := disjoint_union_left.mpr ⟨cf.symm.mono ds' qs,rc.mono_right qs⟩
  have digits (T : Finset V) : (∑ i∈T,δ i)+(∑ i∈T,G.degree i)=T.card*8 := by
    have h := sum_congr (s₁:=T) rfl (fun i _ => show δ i+G.degree i=8 from Nat.sub_add_cancel (cap i))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have tot := digits univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at tot
  have sumD := digits D
  have sumQ := digits Q
  rw [dc] at sumD
  have low := sum_le_sum_of_subset (f:=δ) (subset_univ ((R∪F)∪Q))
  have roots : (∑ i∈R,δ i)=2 := by change (∑ i∈({u,v}:Finset V),(8-G.degree i))=2; rw [sum_pair uv.ne,du,dv]
  rw [sum_union (disjoint_union_left.mpr ⟨rc.mono_right qs,cf.symm.mono_right qs⟩),sum_union rf,roots,
    ←sum_erase_add (s:=F) δ sf] at low
  change 2+((∑ x∈D,δ x)+δ s)+(∑ x∈Q,δ x)≤∑ x,δ x at low
  have vol := remove_vertex_volume G F sf
  rw [show (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card from FiveHighParts.induced_volume G F,size] at vol
  change 2*6=(∑ i∈D,(mask G D i).card)+2*k at vol
  have base := general_cut G D
  rw [mass] at base
  have split := sum_congr (s₁:=D) rfl (fun x _ => show (G.neighborFinset x\D).card+(mask G D x).card=G.degree x from
    (card_sdiff_add_card_inter (G.neighborFinset x) D).trans (G.card_neighborFinset_eq_degree _))
  rw [sum_add_distrib] at split
  have noR (r) (rm : r∈R) (x) (xm : x∈D) : ¬G.Adj r x := by
    intro rx
    have m := (G.mem_neighborFinset _ _).mpr rx
    exact mem_compl.mp (ds' xm) ((mem_insert.mp rm).elim (fun e => mem_union_left _ (e ▸ m))
      (fun e => mem_union_right _ ((mem_singleton.mp e) ▸ m)))
  have zero (r) (rm : r∈R) : mask G D r=∅ := eq_empty_iff_forall_notMem.mpr fun x xm =>
    noR r rm x (mem_inter.mp xm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
  have leaf (i : V) : Independent G {i} := fun a am b bm => by rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
  have dr : Disjoint D R := rf.symm.mono_left ds'
  have ur : u∈R := mem_insert_self u _
  have vr : v∈R := mem_insert_of_mem (mem_singleton_self v)
  have first := shift_into G D {u} (dr.mono_right (singleton_subset_iff.mpr ur)) (leaf u)
  rw [sum_singleton,sum_singleton,zero u ur,card_empty,du] at first
  have second := shift_into G (D∪{u}) {v} (disjoint_union_left.mpr ⟨dr.mono_right (singleton_subset_iff.mpr vr),disjoint_singleton.mpr uv.ne⟩) (leaf v)
  have one : mask G (D∪{u}) v={u} := by
    change G.neighborFinset v∩(D∪{u})={u}
    rw [inter_union_distrib_left,show G.neighborFinset v∩D=∅ from zero v vr,empty_union]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr uv.symm))
  rw [sum_singleton,sum_singleton,one,card_singleton,dv,union_assoc,singleton_union] at second
  change lossOn G univ (fun x => decide (x∈S))+2*7=lossOn G univ (fun x => decide (x∈D∪{u}))+4*1 at second
  have attach := shift_into G S Q sq (fun i im j jm => neighbor_independent G ht s i j (mem_inter.mp im).1 (mem_inter.mp jm).1)
  have jSub : J⊆D := fun i im => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).ne.symm,(mem_inter.mp im).2⟩
  have capRow (x) (xm : x∈Q) : (mask G S x).card≤1+(7-k) := by
    have hit := mask_add G x D R dr
    have nr := one_central_root G ht uv (qs xm)
    change (mask G R x).card=1 at nr
    change (mask G S x).card=(mask G D x).card+(mask G R x).card at hit
    have sub : mask G D x⊆D\J := fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun jm =>
      neighbor_independent G ht s x i (mem_inter.mp xm).1 (mem_inter.mp jm).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)⟩
    have k' := card_le_card sub
    rw [card_sdiff_of_subset jSub,dc] at k'
    change (mask G D x).card≤7-k at k'
    omega
  have bound := sum_le_sum (s:=Q) capRow
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  have ks : k=5 ∨ k=6 := by omega
  have delta : δ s≤1 := by dsimp [δ]; omega
  refine ⟨fun x => decide (x∈S∪Q),?_⟩
  rcases ks with h|h <;> rw [h] at vol bound qrow <;>
    rcases (show δ s=0 ∨ δ s=1 by omega) with b|b <;> rw [b] at qrow low <;>
    omega

/-- A residual hub with at least five neighbors closes the six-edge case
at every possible deficit for a maximal triangle-free graph. -/
theorem adjacent_sevens_six_five_neighbors_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ s∈F,5≤(G.neighborFinset s∩F).card →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size s sf high
  by_contra bad
  have lim := adjacent_sevens_six_deficit_left_86 G sat order mass cap uv du dv bad size
  have budget := single_le_sum (s:=F) (f:=fun i => 8-G.degree i) (fun _ _ => Nat.zero_le _) sf
  change (∑ i∈F,(8-G.degree i))≤1 at lim
  exact bad (high_hub_cut G sat.prop order mass cap uv du dv size s sf (by omega) high)

#print axioms adjacent_sevens_six_five_neighbors_cut_86

open private cover_volume from SixStars
open private meets_two_edges from FiveResidual
open private star_of_no_matching from AdjacentNine

-- A putative obstruction at deficit zero has matching number at most two.
-- Removing both ends of any edge leaves a star and isolated vertices. If every row had size at most two,
-- its two ends and the center of the star would cover at most five edges.
set_option maxHeartbeats 1100000 in
theorem adjacent_sevens_six_full_centers_86 (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∃ s∈F,∃ t∈F,s≠t ∧ 3≤(J s).card ∧ (J s).card≤4 ∧ (J t).card≤4 ∧
      (J s).card+(J t).card=6+(if G.Adj s t then 1 else 0) ∧
      ((J t).card=2 → J t⊆J s) ∧
      ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F J size df
  have fc := (residual_edge_frame G ht order cap uv du dv).1
  change F.card=8 at fc
  have bound (i) (im : i∈F) : (J i).card≤4 := by
    have zero := single_le_sum (s:=F) (f:=fun j => 8-G.degree j) (fun _ _ => Nat.zero_le _) im
    by_contra! high
    exact bad (high_hub_cut G ht order mass cap uv du dv size i im (by omega) high)
  have deny (M : Finset (Finset V)) (three : 3≤M.card)
      (pairs : ∀ p∈M,∃ i∈F,∃ j∈F,G.Adj i j ∧ p={i,j})
      (apart : ∀ p∈M,∀ q∈M,p≠q → Disjoint p q) : False :=
    bad (adjacent_sevens_six_full_matching_cut_86 G ht order mass cap uv du dv size df M three pairs apart)
  obtain ⟨s,sf,ds⟩ : ∃ s∈F,3≤(J s).card := by
    by_contra! low
    have edge : ∃ a∈F,∃ b∈F,G.Adj a b := by
      by_contra! none
      have h := cover_volume G F ∅ (empty_subset _) (fun i im j jm ij => (none i im j jm ij).elim)
      simp [size] at h
    obtain ⟨a,af,b,bf,ab⟩ := edge
    let T : Finset V := {a,b}
    let W := F\T
    have sub : T⊆F := insert_subset af (singleton_subset_iff.mpr bf)
    have wc : W.Nonempty := card_pos.mp (by change 0<(F\T).card; rw [card_sdiff_of_subset sub,fc]; simp [T,ab.ne])
    have no (i) (im : i∈W) (j) (jm : j∈W) (p) (pm : p∈W) (q) (qm : q∈W)
        (ij : G.Adj i j) (pq : G.Adj p q) (dis : Disjoint ({i,j}:Finset V) {p,q}) : False := by
      have inc : ({i,j}:Finset V)∪{p,q}⊆W := union_subset (insert_subset im (singleton_subset_iff.mpr jm)) (insert_subset pm (singleton_subset_iff.mpr qm))
      have hit := meets_two_edges G deny (mem_sdiff.mp im).1 (mem_sdiff.mp jm).1 (mem_sdiff.mp pm).1 (mem_sdiff.mp qm).1 ij pq dis af bf ab
      exact hit.elim (fun h => (mem_sdiff.mp (inc h)).2 (mem_insert_self a _)) (fun h => (mem_sdiff.mp (inc h)).2 (mem_insert_of_mem (mem_singleton_self b)))
    obtain ⟨t,tw,star⟩ := star_of_no_matching G ht W wc no
    let E := insert t T
    have subE : E⊆F := insert_subset (mem_sdiff.mp tw).1 sub
    have ec : E.card=3 := by change (insert t T).card=3; rw [card_insert_of_notMem (mem_sdiff.mp tw).2]; simp [T,ab.ne]
    have vol := cover_volume G F E subE (fun i im j jm ij => by
      by_cases h : i∈T
      · exact Or.inl (mem_insert_of_mem h)
      by_cases k : j∈T
      · exact Or.inr (mem_insert_of_mem k)
      exact (star i (mem_sdiff.mpr ⟨im,h⟩) j (mem_sdiff.mpr ⟨jm,k⟩) ij).imp (fun e => mem_insert.mpr (Or.inl e)) (fun e => mem_insert.mpr (Or.inl e)))
    have lim := sum_le_sum (s:=E) (fun i im => show (mask G F i).card≤2 from Nat.le_of_lt_succ (low i (subE im)))
    have ae : a∈E := mem_insert_of_mem (mem_insert_self a _)
    have be : b∈E := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b))
    have positive := card_pos.mpr (show (mask G E a).Nonempty from ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,be⟩⟩)
    have term := single_le_sum (s:=E) (f:=fun x => (mask G E x).card) (fun _ _ => Nat.zero_le _) ae
    rw [size] at vol; rw [sum_const,ec,Nat.nsmul_eq_mul] at lim
    omega
  let K := F.erase s
  have no (i) (im : i∈K) (j) (jm : j∈K) (p) (pm : p∈K) (q) (qm : q∈K)
      (ij : G.Adj i j) (pq : G.Adj p q) (apart : Disjoint ({i,j}:Finset V) {p,q}) : False := by
    let A : Finset V := {i,j}
    let B : Finset V := {p,q}
    have off : s∉A∪B := by simp only [A,B,mem_union,mem_insert,mem_singleton]; grind [mem_erase.mp im,mem_erase.mp jm,mem_erase.mp pm,mem_erase.mp qm]
    have incl : J s⊆A∪B := fun y ym => (meets_two_edges G deny (mem_erase.mp im).2 (mem_erase.mp jm).2
      (mem_erase.mp pm).2 (mem_erase.mp qm).2 ij pq apart sf (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)).resolve_left off
    have one (i j : V) (ij : G.Adj i j) : ((J s)∩{i,j}).card≤1 := by
      by_cases si : i∈J s
      · have sj : j∉J s := fun h => neighbor_independent G ht s i j (mem_inter.mp si).1 (mem_inter.mp h).1 ij
        exact (card_le_card (show J s∩{i,j}⊆{i} from fun y ym => by
          rcases mem_insert.mp (mem_inter.mp ym).2 with e|e
          · exact mem_singleton.mpr e
          · exact False.elim (sj ((mem_singleton.mp e) ▸ (mem_inter.mp ym).1)))).trans_eq (card_singleton i)
      · exact (card_le_card (show J s∩{i,j}⊆{j} from fun y ym => (mem_insert.mp (mem_inter.mp ym).2).resolve_left
          (fun e => si (e ▸ (mem_inter.mp ym).1)))).trans_eq (card_singleton j)
    have union := card_union_le (J s∩A) (J s∩B)
    rw [←inter_union_distrib_left,inter_eq_left.mpr incl] at union
    have x : (J s∩A).card≤1 := one i j ij
    have y : (J s∩B).card≤1 := one p q pq
    omega
  obtain ⟨t,tk,cov⟩ := star_of_no_matching G ht K (card_pos.mp (show 0<(F.erase s).card by rw [card_erase_of_mem sf,fc]; decide)) no
  obtain ⟨ts,tf⟩ := mem_erase.mp tk
  have cover (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) : i=s ∨ i=t ∨ j=s ∨ j=t := by
    by_cases e : i=s
    · tauto
    by_cases f : j=s
    · tauto
    rcases cov i (mem_erase.mpr ⟨e,im⟩) j (mem_erase.mpr ⟨f,jm⟩) ij with k|k <;> tauto
  let E : Finset V := {s,t}
  have eSub : E⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have k := cover_volume G F E eSub (fun i im j jm ij => by
    simp only [E,mem_insert,mem_singleton]; rcases cover i im j jm ij with h|h|h|h <;> tauto)
  have costs : (∑ i∈E,(mask G F i).card)=(J s).card+(J t).card := sum_pair ts.symm
  rw [size,costs,show (∑ i∈E,(mask G E i).card)=(mask G E s).card+(mask G E t).card from sum_pair ts.symm] at k
  have degrees : (J s).card+(J t).card=6+(if G.Adj s t then 1 else 0) := by
    by_cases st : G.Adj s t
    · have x : mask G E s={t} := by ext i; simp [mask,E,st]
      have y : mask G E t={s} := by ext i; simp [mask,E,st.symm]
      rw [x,y,card_singleton,card_singleton] at k; rw [if_pos st]; omega
    · have x : mask G E s=∅ := by ext i; simp [mask,E]; grind [G.loopless.irrefl]
      have y : mask G E t=∅ := by ext i; simp [mask,E]; grind [G.loopless.irrefl, G.adj_comm]
      rw [x,y,card_empty] at k; rw [if_neg st]; omega
  refine ⟨s,sf,t,tf,ts.symm,ds,bound s sf,bound t tf,degrees,?_,cover⟩
  intro two x xt
  have st : ¬G.Adj s t := by
    intro edge
    rw [if_pos edge,two] at degrees
    have := bound s sf
    omega
  have tx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xt).1
  have xf := (mem_inter.mp xt).2
  have xs : x≠s := fun e => st (e ▸ tx.symm)
  have full (i) (im : i∈F) : G.degree i=8 := by
    have zero := single_le_sum (s:=F) (f:=fun j => 8-G.degree j) (fun _ _ => Nat.zero_le _) im
    have := cap i
    omega
  have min := (residual_edge_frame G ht order cap uv du dv).2.2.2.2 t tf x xf tx
  change 4≤(J t).card+(8-G.degree t)+((J x).card+(8-G.degree x)) at min
  rw [two,full t tf,full x xf] at min
  by_contra off
  have miss : ¬G.Adj x s := fun adj => off (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,xf⟩)
  have sub : J x⊆{t} := by
    intro i im
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    have cases := cover x xf i (mem_inter.mp im).2 adj
    rcases (cases.resolve_left xs).resolve_left tx.ne.symm with eq|eq
    · exact False.elim (miss (eq ▸ adj))
    · exact mem_singleton.mpr eq
  have small := (card_le_card sub).trans_eq (card_singleton t)
  omega

#print axioms adjacent_sevens_six_full_centers_86
end Erdos23AdjacentNine
