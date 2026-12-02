import NineReroot

open Finset SimpleGraph
namespace Erdos23AdjacentNine.SevenWidth
open private mask mask_disjoint mask_add internal_sum neighbor_independent residual_edge_frame Independent independent_zero FiveHighParts.induced_volume from AdjacentNine
open private ElevenBalanced.number ElevenBalanced.mass_identity ElevenBalanced.present from BalancedShape
open private ElevenBipartite.measure from ElevenBipartite
open private ResidualSupports.common_neighbor ResidualSupports.row_card from Support13
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open ElevenBalanced (raw)

-- A balanced four-by-four graph of maximum degree two with no induced
-- four-vertex path cannot have seven edges. The columns encode nonedges.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ a b c d : Fin 16,a≤b → b≤c → c≤d →
    ElevenBalanced.present a+ElevenBalanced.present b+ElevenBalanced.present c+ElevenBalanced.present d=7 →
    let g := raw ![a,b,c,d]
    (∀ i,(univ.filter (fun j => g i j)).card≤2) →
    (∀ i j k l,g i j=true → g j k=true → g k l=true → g i l=true) → False := by
  intro a
  fin_cases a <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- For neighbourhood counts a in U and b in D, none of the a*b pairs
-- can be adjacent. Each selected row can miss three opposite vertices
-- at full degree and residual width four. Further misses cost deficit.
private theorem price : ∀ a b : Fin 7,
    a.val*(b.val-3)+b.val*(a.val-3)≤2 → a.val+b.val≤6 := by decide

/-- If every central neighbourhood hits the residual in at most four
vertices, each vertex sees at most six central vertices. The shortfall
from six for residual vertices is controlled by the residual edge count. -/
theorem adjacent_sevens_four_row_support_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    let e := (G.induce (F:Set V)).edgeFinset.card
    (∀ x∈C,(G.neighborFinset x∩F).card≤4) →
    (∀ z : V,(G.neighborFinset z∩C).card≤6) ∧
    16+(∑ f∈F,(6-(G.neighborFinset f∩C).card))=2*e+(∑ f∈F,(8-G.degree f)) ∧
    16+(∑ f∈F,(6-(G.neighborFinset f∩C).card))≤2*e+2 := by
  classical
  intro F C e narrow
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let K := ({u,v}:Finset V)ᶜ
  let d (x : V) := 8-G.degree x
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  change U.card=6 at uc
  change D.card=6 at dc
  have ck : C⊆K := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ x∈K,d x)≤2 at budget
  obtain ⟨ru,rd⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have load (z : V) (S T : Finset V) (sc : S⊆C)
      (row : ∀ x∈S,(T\G.neighborFinset x).card+1=(mask G F x).card+d x) :
      (mask G S z).card*((mask G T z).card-3)≤∑ x∈mask G S z,d x := by
    have cost (x) (xm : x∈mask G S z) : (mask G T z).card-3≤d x := by
      obtain ⟨zx,xs⟩ := mem_inter.mp xm
      have blocked : mask G T z⊆T\G.neighborFinset x := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,
        fun xy => neighbor_independent G sat.prop z x y zx (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp xy)⟩
      have h := card_le_card blocked
      have j := row x xs
      have n : (mask G F x).card≤4 := narrow x (sc xs)
      omega
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum cost
  have bound (z) : (mask G C z).card≤6 := by
    let A := mask G U z
    let B := mask G D z
    have l := load z U D (join ▸ subset_union_left) ru
    have r := load z D U (join ▸ subset_union_right) rd
    have ds : Disjoint A B := sep.mono inter_subset_right inter_subset_right
    have subA : A⊆U := inter_subset_right
    have subB : B⊆D := inter_subset_right
    have united : A∪B⊆K := (union_subset_union subA subB).trans (join.symm ▸ ck)
    have paid := (sum_le_sum_of_subset (f:=d) united).trans budget
    rw [sum_union ds] at paid
    have ca := card_le_card subA
    have cb := card_le_card subB
    let a : Fin 7 := ⟨A.card,by omega⟩
    let b : Fin 7 := ⟨B.card,by omega⟩
    change A.card*(B.card-3)≤∑ x∈A,d x at l
    change B.card*(A.card-3)≤∑ x∈B,d x at r
    rw [←join,mask_add G _ U D sep]
    exact price a b ((Nat.add_le_add l r).trans paid)
  refine ⟨bound,?_⟩
  obtain ⟨fc,_,_,vol,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  have sums := sum_congr (s₁:=F) rfl (fun i im => vol i im)
  change (∑ i∈F,((mask G C i).card+((mask G F i).card+d i)))=(∑ _i∈F,8) at sums
  have edges : (∑ i∈F,(mask G F i).card)=2*e := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,edges,sum_const,fc,Nat.nsmul_eq_mul] at sums
  have fill := sum_congr (s₁:=F) rfl (fun x _ => Nat.sub_add_cancel (bound x))
  rw [sum_add_distrib,sum_const,fc,Nat.nsmul_eq_mul] at fill
  have fk : F⊆K := by
    intro i im
    have no : ¬G.Adj u i ∧ ¬G.Adj v i := by simpa [F] using im
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact no.2 uv.symm
    · exact no.1 uv
  have two := (sum_le_sum_of_subset (f:=d) fk).trans budget
  change 16+(∑ f∈F,(6-(mask G C f).card))=2*e+(∑ f∈F,d f) ∧
    16+(∑ f∈F,(6-(mask G C f).card))≤2*e+2
  omega
#print axioms adjacent_sevens_four_row_support_86

private theorem balanced_supports (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=7 →
    (∀ x∈C,(mask G F x).card≤4) →
    (∀ f∈F,(mask G C f).card=6) ∧
      ∃ P⊆F,P.card=4 ∧ Independent G P ∧ Independent G (F\P) := by
  classical
  intro F C size alpha
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let J := mask G F
  obtain ⟨join,_,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change U.card=6 at uc
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have filled (S : Finset V) (m : S∈({U,D}:Finset (Finset V))) (sc : S.card=6) (sub : S⊆C) :
      ∀ x∈S,(J x).card=4 := by
    have low := (TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv S m).1
    change 31≤(G.induce (F:Set V)).edgeFinset.card+∑ i∈S,(J i).card at low
    rw [size] at low
    have lim (x) (xm : x∈S) : (J x).card≤4 := alpha x (sub xm)
    apply (sum_eq_sum_iff_of_le lim).mp
    have hi := sum_le_sum lim
    rw [sum_const,sc,Nat.nsmul_eq_mul] at hi ⊢
    omega
  have wu := filled U (by simp) uc (join ▸ subset_union_left)
  have wd := filled D (by simp) dc (join ▸ subset_union_right)
  have opp (x y : V) (xu : x∈U) (yd : y∈D) (xy : G.Adj x y) : J x∪J y=F := by
    have sep : Disjoint (J x) (J y) := mask_disjoint G sat.prop F xy
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change F.card≤(J x∪J y).card
    rw [card_union_of_disjoint sep,wu x xu,wd y yd,fc]
  obtain ⟨bound,_,short⟩ := adjacent_sevens_four_row_support_86 G sat order mass cap uv du dv alpha
  change 16+(∑ f∈F,(6-(mask G C f).card))≤2*(G.induce (F:Set V)).edgeFinset.card+2 at short
  rw [size] at short
  have eq : (∑ f∈F,(6-(mask G C f).card))=0 := by omega
  have six (f) (fm : f∈F) : (mask G C f).card=6 := by
    have zero := (sum_eq_zero_iff.mp eq) f fm
    have hi : (mask G C f).card≤6 := bound f
    omega
  refine ⟨six,?_⟩
  obtain ⟨x,xu⟩ := card_pos.mp (show 0<U.card by omega)
  -- A central edge exists even without knowing which vertices have full degree:
  -- the opposite side contains six vertices, and a width-four row can miss
  -- at most five of them under the two-unit nonroot degree budget.
  have xm : x∈C := join ▸ mem_union_left D xu
  let K := ({u,v}:Finset V)ᶜ
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have h := (sum_le_sum_of_subset (f:=fun z => 8-G.degree z)
    (singleton_subset_iff.mpr (mem_compl.mpr (mem_sdiff.mp xm).2 : x∈K))).trans budget
  rw [sum_singleton] at h
  have row := (TwelveResidual.central_pairs G sat cap uv du dv).1 x xu
  change (D\G.neighborFinset x).card+1=(J x).card+(8-G.degree x) at row
  rw [wu x xu,card_sdiff,dc] at row
  change 6-(mask G D x).card+1=4+(8-G.degree x) at row
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<(mask G D x).card by omega)
  have cover := opp x y xu (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have subs : F\J x⊆J y := fun z zm => (mem_union.mp (cover.symm ▸ (mem_sdiff.mp zm).1)).resolve_left (mem_sdiff.mp zm).2
  refine ⟨J x,inter_subset_right,wu x xu,?_,?_⟩
  · exact fun a am b bm => neighbor_independent G sat.prop x a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  · exact fun a am b bm => neighbor_independent G sat.prop y a b (mem_inter.mp (subs am)).1 (mem_inter.mp (subs bm)).1

/-- When the eight common nonneighbours span seven edges, some vertex
on a root side sees at least five of them. Its neighbours there are independent. -/
theorem adjacent_sevens_seven_five_neighbours_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=7 →
    ∃ x∈C,5≤(G.neighborFinset x∩F).card := by
  classical
  intro F C size
  by_contra! narrow
  obtain ⟨six,P,pf,pc,ip,iq⟩ := balanced_supports G sat order mass cap uv du dv size
    (fun x xm => show (mask G F x).card≤4 from Nat.le_of_lt_succ (narrow x xm))
  let S := mask G C
  change ∀ f∈F,(S f).card=6 at six
  obtain ⟨fc,cc,parts,vol,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  have deg (a) (af : a∈F) : (mask G F a).card≤2 := by
    have eq := vol a af
    change (S a).card+((mask G F a).card+(8-G.degree a))=8 at eq
    rw [six a af] at eq
    omega
  have compl (a b) (af : a∈F) (bf : b∈F) (ab : G.Adj a b) : S a=C\S b := by
    have apart : Disjoint (S a) (S b) := mask_disjoint G sat.prop C ab
    refine eq_of_subset_of_card_le (fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,disjoint_left.mp apart im⟩) ?_
    rw [card_sdiff_of_subset (show S b⊆C from inter_subset_right),six a af,six b bf,cc]
  have close (a b c d) (af : a∈F) (bf : b∈F) (cf : c∈F) (df : d∈F)
      (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) : G.Adj a d := by
    have same := (compl a b af bf ab).trans (compl c b cf bf bc.symm).symm
    have dis : Disjoint (S a) (S d) := same.symm ▸ (mask_disjoint G sat.prop C cd : Disjoint (S c) (S d))
    obtain ⟨i,im⟩ := card_pos.mp (show 0<(S a).card by rw [six a af]; decide)
    have diff : S a≠S d := fun h => disjoint_left.mp dis im (h ▸ im)
    by_contra gap
    obtain ⟨w,aw,dw⟩ := ResidualSupports.common_neighbor G sat (fun eq => diff (congrArg S eq)) gap
    have h : w∈mask G C a∪mask G F a := (parts a af).symm ▸ (G.mem_neighborFinset _ _).mpr aw
    rcases mem_union.mp h with wc|wf
    · exact disjoint_left.mp dis wc (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr dw,(mem_inter.mp wc).2⟩)
    · have wm := (mem_inter.mp wf).2
      exact diff ((compl a w af wm aw).trans (compl d w df wm dw).symm)
  obtain ⟨r,e,ranked,rel⟩ := ElevenBalanced.number G F P pf fc pc ip iq
  have count := ElevenBipartite.measure G F e (raw r) rel
  rw [size,ElevenBalanced.mass_identity] at count
  have numbered (i : Fin 8) : (univ.filter (fun j => raw r i j)).card≤2 := by
    have eq := ResidualSupports.row_card G e (e i).1
    rw [←show (univ.filter (fun j => G.Adj (e i).1 (e j).1))=univ.filter (fun j => raw r i j) from
      filter_congr (s:=univ) (fun j _ => rel i j),eq]
    exact deg (e i).1 (e i).2
  have vec : ![r 0,r 1,r 2,r 3]=r := by funext i; fin_cases i <;> rfl
  have impossible := table (r 0) (r 1) (r 2) (r 3) (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (by omega)
  dsimp only at impossible
  rw [vec] at impossible
  exact impossible numbered (fun a b c d ab bc cd => (rel a d).mp
    (close _ _ _ _ (e a).2 (e b).2 (e c).2 (e d).2 ((rel a b).mpr ab) ((rel b c).mpr bc) ((rel c d).mpr cd)))
#print axioms adjacent_sevens_seven_five_neighbours_86

-- In the two-edge equality case every vertex of L must see both available
-- vertices of T outside the opposite triple B and the root t. If either
-- of those two vertices has width four, all of L have the same residual
-- neighbours. Saturation then makes the whole triple see the same endpoint
-- of a matching edge, contradicting the matching.
private theorem thin_outside (ht : G.CliqueFree 3) (F R S T L B : Finset V) (t : V)
    (d : V → ℕ) (fc : F.card=8) (tc : T.card=6) (lc : L.card=3) (bc : B.card=3)
    (ls : L⊆S) (bt : B⊆T) (lr : L⊆R) (br : B⊆R) (tm : t∈T\B)
    (avoid : ∀ a∈L,¬G.Adj a t)
    (row : ∀ a∈S,(T\G.neighborFinset a).card+1=(mask G F a).card+d a)
    (tight : ∀ a∈R,(mask G R a).card+d a=1 ∧ (mask G F a).card=4)
    (force : ∀ a∈L,∀ b∈B,Disjoint (mask G F a) (mask G F b) → G.Adj a b)
    (edge : ∃ a∈L,∃ b∈B,G.Adj a b) :
    ∀ z∈(T\B).erase t,(mask G F z).card≠4 := by
  classical
  let Z := (T\B).erase t
  have zc : Z.card=2 := by
    change ((T\B).erase t).card=2
    rw [card_erase_of_mem tm,card_sdiff_of_subset bt,tc,bc]
  intro z zm wz
  have comp (a) (am : a∈L) : mask G F a=F\mask G F z := by
    have eq := tight a (lr am)
    have h := row a (ls am)
    rw [card_sdiff,tc,eq.2] at h
    change 6-(mask G T a).card+1=4+d a at h
    have le := card_le_card (show mask G T a⊆T from inter_subset_right)
    rw [tc] at le
    have cover : mask G T a⊆mask G B a∪Z := by
      intro j jm
      obtain ⟨aj,jt⟩ := mem_inter.mp jm
      by_cases jb : j∈B
      · exact mem_union_left _ (mem_inter.mpr ⟨aj,jb⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => avoid a am ((G.mem_neighborFinset _ _).mp (e ▸ aj)),mem_sdiff.mpr ⟨jt,jb⟩⟩)
    have count := card_union_le (mask G B a) Z
    have sub : mask G B a⊆mask G R a := fun j jm => mem_inter.mpr ⟨(mem_inter.mp jm).1,br (mem_inter.mp jm).2⟩
    have bound := card_le_card sub
    have same : mask G T a=mask G B a∪Z := eq_of_subset_of_card_le cover (by omega)
    have az : z∈mask G T a := same.symm ▸ mem_union_right _ zm
    have apart := mask_disjoint G ht F ((G.mem_neighborFinset _ _).mp (mem_inter.mp az).1)
    refine eq_of_subset_of_card_le (fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,disjoint_left.mp apart jm⟩) ?_
    rw [card_sdiff_of_subset (show mask G F z⊆F from inter_subset_right),wz,fc,eq.2]
  obtain ⟨p,pm,q,qm,pq⟩ := edge
  have dis := mask_disjoint G ht F pq
  have all : L⊆mask G R q := by
    intro a am
    have same := (comp a am).trans (comp p pm).symm
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (force a am q qm (same.symm ▸ dis)).symm,lr am⟩
  have h := card_le_card all
  have t1 := (tight q (br qm)).1
  omega

/-- In a counterexample with no independent residual five-set, the original
residual has eight or nine edges. At the new roots the two independent triples
span three to six edges. At six edges all their vertices have full degree
in the ambient graph and positive degree between the triples. -/
theorem adjacent_sevens_sparse_triple_bounds_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    (∀ I⊆F,(∀ a∈I,∀ b∈I,¬G.Adj a b) → I.card≤4) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (8≤(G.induce (F:Set V)).edgeFinset.card ∧ (G.induce (F:Set V)).edgeFinset.card≤9) ∧
    ∃ x∈U,∃ y∈D,G.Adj x y ∧ G.degree x=8 ∧ G.degree y=8 ∧
      let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
      let P := U\G.neighborFinset y
      let Q := D\G.neighborFinset x
      let r := (G.induce (R:Set V)).edgeFinset.card
      let d (a : V) := 8-G.degree a
      P.card=3 ∧ Q.card=3 ∧ P∪Q=R ∧
      (∀ a∈R,1+(4-(G.neighborFinset a∩F).card)≤(G.neighborFinset a∩R).card+d a) ∧
      3≤r ∧ r≤6 ∧
      (r=6 → ∀ a∈R,G.degree a=8 ∧ 1≤(G.neighborFinset a∩R).card) := by
  classical
  intro F U D alpha bad
  obtain ⟨low,size⟩ := TenFinish.adjacent_sevens_counterexample_seven_to_nine_86 G sat order mass cap uv du dv bad
  change 7≤(G.induce (F:Set V)).edgeFinset.card at low
  change (G.induce (F:Set V)).edgeFinset.card≤9 at size
  have notSeven : (G.induce (F:Set V)).edgeFinset.card≠7 := by
    intro seven
    obtain ⟨z,_,wide⟩ := adjacent_sevens_seven_five_neighbours_86 G sat order mass cap uv du dv seven
    have small := alpha (G.neighborFinset z∩F) inter_subset_right
      (fun a am b bm => neighbor_independent G sat.prop z a b (mem_inter.mp am).1 (mem_inter.mp bm).1)
    change 5≤(G.neighborFinset z∩F).card at wide
    omega
  refine ⟨⟨by omega,size⟩,?_⟩
  obtain ⟨x,xu,y,yd,xy,dx,dy,pc,qc,apart,join,ip,iq,upper⟩ :=
    NineCover.adjacent_sevens_sparse_second_roots_86 G sat order mass cap uv du dv size alpha bad
  refine ⟨x,xu,y,yd,xy,dx,dy,?_⟩
  intro R P Q r d
  change P.card=3 at pc
  change Q.card=3 at qc
  change P∪Q=R at join
  change Disjoint P Q at apart
  change 2*r+(∑ a∈R,d a)≤12 at upper
  obtain ⟨base,sideSep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  change U∪D=C at base
  let K := ({u,v}:Finset V)ᶜ
  have rk : R⊆K := by
    have toC : R⊆C := join ▸ base ▸ union_subset_union (show P⊆U from sdiff_subset) (show Q⊆D from sdiff_subset)
    exact toC.trans (fun a m => mem_compl.mpr (mem_sdiff.mp m).2)
  have budget := (sum_le_sum_of_subset (f:=d) rk).trans
    (FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right)
  have rc : R.card=6 := by rw [←join,card_union_of_disjoint apart,pc,qc]
  have lim (a) : (mask G F a).card≤4 := alpha _ inter_subset_right
    (fun z zm w wm => neighbor_independent G sat.prop a z w (mem_inter.mp zm).1 (mem_inter.mp wm).1)
  obtain ⟨ru,rd⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have onSide (S T B : Finset V) (t a : V) (tc : T.card=6) (bc : B.card=3) (sub : B⊆T)
      (br : B⊆R) (tm : t∈T\B) (no : ¬G.Adj a t) (am : a∈S)
      (row : ∀ z∈S,(T\G.neighborFinset z).card+1=(mask G F z).card+d z) :
      1+(4-(mask G F a).card)≤(mask G R a).card+d a := by
    let Z := (T\B).erase t
    have zc : Z.card=2 := by
      change ((T\B).erase t).card=2
      rw [card_erase_of_mem tm,card_sdiff_of_subset sub,tc,bc]
    have cover : mask G T a⊆(mask G R a)∪Z := by
      intro j jm
      obtain ⟨aj,jt⟩ := mem_inter.mp jm
      by_cases jb : j∈B
      · exact mem_union_left _ (mem_inter.mpr ⟨aj,br jb⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => no ((G.mem_neighborFinset _ _).mp (eq ▸ aj)),mem_sdiff.mpr ⟨jt,jb⟩⟩)
    have bd := (card_le_card cover).trans (card_union_le ..)
    rw [zc] at bd
    have h := row a am
    rw [card_sdiff,tc] at h
    change 6-(mask G T a).card+1=(mask G F a).card+d a at h
    have m := card_le_card (show mask G T a⊆T from inter_subset_right)
    rw [tc] at m
    have := lim a
    omega
  have charge (a) (am : a∈R) : 1+(4-(mask G F a).card)≤(mask G R a).card+d a := by
    rcases mem_union.mp (join.symm ▸ am) with ap|aq
    · have yn : y∉Q := fun h => (mem_sdiff.mp h).2 ((G.mem_neighborFinset _ _).mpr xy)
      exact onSide U D Q y a dc qc sdiff_subset (join ▸ subset_union_right)
        (mem_sdiff.mpr ⟨yd,yn⟩) (fun h => (mem_sdiff.mp ap).2 ((G.mem_neighborFinset _ _).mpr h.symm)) (mem_sdiff.mp ap).1 ru
    · have xn : x∉P := fun h => (mem_sdiff.mp h).2 ((G.mem_neighborFinset _ _).mpr xy.symm)
      exact onSide D U P x a uc pc sdiff_subset (join ▸ subset_union_left)
        (mem_sdiff.mpr ⟨xu,xn⟩) (fun h => (mem_sdiff.mp aq).2 ((G.mem_neighborFinset _ _).mpr h.symm)) (mem_sdiff.mp aq).1 rd
  have lo (a) (am : a∈R) : 1≤(mask G R a).card+d a := by have := charge a am; omega
  have vol : (∑ a∈R,(mask G R a).card)=2*r := FiveHighParts.induced_volume G R
  have lower := sum_le_sum lo
  rw [sum_const,rc,Nat.nsmul_eq_mul,sum_add_distrib,vol] at lower
  change Disjoint U D at sideSep
  obtain ⟨fc,cc,_,volume,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  have notTwo : r≠2 := by
    intro two
    have exactSum : (∑ _a∈R,1)=(∑ a∈R,((mask G R a).card+d a)) := by
      rw [sum_const,rc,Nat.nsmul_eq_mul,sum_add_distrib,vol]; omega
    have tight (a) (am : a∈R) : (mask G R a).card+d a=1 ∧ (mask G F a).card=4 := by
      have eq := (sum_eq_sum_iff_of_le lo).mp exactSum a am
      have h := charge a am
      have m := lim a
      omega
    have fs : F⊆K := by
      intro a af
      have no : ¬G.Adj u a ∧ ¬G.Adj v a := by simpa [F] using af
      apply mem_compl.mpr
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact no.2 uv.symm
      · exact no.1 uv
    have rC : R⊆C := join ▸ base ▸ union_subset_union (show P⊆U from sdiff_subset) (show Q⊆D from sdiff_subset)
    have rf : Disjoint R F := disjoint_left.mpr (fun _ rm fm => mem_compl.mp fm (mem_sdiff.mp (rC rm)).1)
    have pay := (sum_le_sum_of_subset (f:=d) (union_subset rk fs)).trans (FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right)
    rw [sum_union rf] at pay
    have paid : (∑ a∈F,d a)=0 := by omega
    have force (a) (au : a∈U) (b) (bd : b∈D) (disF : Disjoint (mask G F a) (mask G F b)) : G.Adj a b := by
      by_contra gap
      have ne : a≠b := fun eq => disjoint_left.mp sideSep au (eq ▸ bd)
      obtain ⟨w,aw,bw⟩ := ResidualSupports.common_neighbor G sat ne gap
      have wf : w∈F := mem_compl.mpr (fun hm => (mem_union.mp hm).elim
        (fun uw => neighbor_independent G sat.prop u a w (mem_erase.mp au).2 uw aw)
        (fun vw => neighbor_independent G sat.prop v b w (mem_erase.mp bd).2 vw bw))
      exact disjoint_left.mp disF (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr aw,wf⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr bw,wf⟩)
    have edge : ∃ a∈P,∃ b∈Q,G.Adj a b := by
      by_contra! no
      have ind : Independent G R := by
        intro a am b bm
        rcases mem_union.mp (join.symm ▸ am) with ap|aq <;> rcases mem_union.mp (join.symm ▸ bm) with bp|bq
        · exact ip a ap b bp
        · exact no a ap b bq
        · exact fun ab => no b bp a aq ab.symm
        · exact iq a aq b bq
      have empty := independent_zero G R ind
      omega
    let A := (U\P).erase x
    let B := (D\Q).erase y
    have xm : x∈U\P := mem_sdiff.mpr ⟨xu,fun m => (mem_sdiff.mp m).2 ((G.mem_neighborFinset _ _).mpr xy.symm)⟩
    have ym : y∈D\Q := mem_sdiff.mpr ⟨yd,fun m => (mem_sdiff.mp m).2 ((G.mem_neighborFinset _ _).mpr xy)⟩
    have ps : P⊆U := sdiff_subset
    have qs : Q⊆D := sdiff_subset
    have pr : P⊆R := join ▸ subset_union_left
    have qr : Q⊆R := join ▸ subset_union_right
    have forb := thin_outside G sat.prop F R U D P Q y d fc dc pc qc ps qs pr qr ym
      (fun a am ay => (mem_sdiff.mp am).2 ((G.mem_neighborFinset _ _).mpr ay.symm)) ru tight
      (fun a ap b bq => force a (ps ap) b (qs bq)) edge
    obtain ⟨p0,pm0,q0,qm0,edge0⟩ := edge
    have fora := thin_outside G sat.prop F R D U Q P x d fc uc qc pc qs ps qr pr xm
      (fun a am ax => (mem_sdiff.mp am).2 ((G.mem_neighborFinset _ _).mpr ax.symm)) rd tight
      (fun b bq a ap h => (force a (ps ap) b (qs bq) h.symm).symm) ⟨q0,qm0,p0,pm0,edge0.symm⟩
    have asub : A⊆U := (erase_subset ..).trans sdiff_subset
    have bsub : B⊆D := (erase_subset ..).trans sdiff_subset
    have sel : A∪B⊆C := base ▸ union_subset_union asub bsub
    have ac : A.card=2 := by change ((U\P).erase x).card=2; rw [card_erase_of_mem xm,card_sdiff_of_subset ps,uc,pc]
    have bc : B.card=2 := by change ((D\Q).erase y).card=2; rw [card_erase_of_mem ym,card_sdiff_of_subset qs,dc,qc]
    have lose (z) (zm : z∈A∪B) : 1≤4-(mask G F z).card := by
      have ne := (mem_union.mp zm).elim (fora z) (forb z)
      have bound := lim z
      omega
    have shortage := (sum_le_sum lose).trans (sum_le_sum_of_subset (f:=fun z => 4-(mask G F z).card) sel)
    rw [sum_const,Nat.nsmul_eq_mul,card_union_of_disjoint (sideSep.mono asub bsub),ac,bc] at shortage
    have widths := sum_congr (s₁:=C) rfl (fun z _ => Nat.sub_add_cancel (lim z))
    rw [sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul] at widths
    have sums := sum_congr (s₁:=F) rfl (fun i im => volume i im)
    change (∑ i∈F,((mask G C i).card+((mask G F i).card+d i)))=(∑ _i∈F,8) at sums
    have intF : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
    rw [sum_add_distrib,sum_add_distrib,intF,paid,internal_sum G F C,sum_const,fc,Nat.nsmul_eq_mul] at sums
    omega
  refine ⟨pc,qc,join,charge,by omega,by omega,?_⟩
  · intro six a am
    have zero : (∑ b∈R,d b)=0 := by omega
    have z := (sum_eq_zero_iff.mp zero) a am
    have h := lo a am
    have cp := cap a
    dsimp only [d] at z h
    change G.degree a=8 ∧ 1≤(mask G R a).card
    omega
#print axioms adjacent_sevens_sparse_triple_bounds_86
end Erdos23AdjacentNine.SevenWidth
