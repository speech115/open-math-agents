import PentagonTwelve
/-! Extending residual partitions and cuts formed from a vertex neighborhood. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
namespace AttachmentCut
open private residual_edge_frame mask mask_add mask_disjoint neighbor_independent Independent independent_zero
  volume_union internal_sum loss_by_sides FiveHighParts.induced_volume general_cut tight_single three_internal from AdjacentNine
open private ResidualSupports.common_neighbor from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact smaller loss over both orientations of the same residual partition,
with the two root neighborhoods colored oppositely. Loss counts ordered pairs. -/
theorem adjacent_sevens_orientation_identity (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    let d := ∑ i∈F,(8-G.degree i)
    let count (X Y : Finset V) := ∑ i∈X,(G.neighborFinset i∩Y).card
    let e := (G.induce (F:Set V)).edgeFinset.card
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q →
    let k := (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card
    let m := min (lossOn G univ (fun x => decide (x∈A∪P))) (lossOn G univ (fun x => decide (x∈A∪Q)))
    m+2*e+d+Nat.dist (count P A+count Q B) (count Q A+count P B)=64+2*k := by
  classical
  intro A B F d count e P Q join pq k m
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have fc : F.card=8 := by
    change (A∪B)ᶜ.card=8
    rw [card_compl,order,card_union_of_disjoint ab]
    change 22-((G.neighborFinset u).card+(G.neighborFinset v).card)=8
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,du,dv]
  have sep : Disjoint (A∪B) (P∪Q) := join ▸ disjoint_compl_right
  have cover : (A∪B)∪(P∪Q)=univ := join ▸ union_compl _
  have free (x) : Independent G (G.neighborFinset x) := fun i im j jm => neighbor_independent G ht x i j im jm
  have complement (S T U W : Finset V) (apart : Disjoint (S∪T) (U∪W)) (all' : (S∪T)∪(U∪W)=univ) :
      (S∪T)ᶜ=U∪W := by
    ext i
    have m := all'.symm ▸ mem_univ i
    exact ⟨fun h => (mem_union.mp m).resolve_left (mem_compl.mp h),
      fun h => mem_compl.mpr fun n => Finset.disjoint_left.mp apart n h⟩
  have cost (S T : Finset V) (st : Disjoint S T) (total : S∪T=P∪Q) :
      lossOn G univ (fun x => decide (x∈A∪S))=
        2*((G.induce (S:Set V)).edgeFinset.card+(G.induce (T:Set V)).edgeFinset.card+count S A+count T B) := by
    have j' : (A∪B)∪(S∪T)=univ := total ▸ cover
    have dc : Disjoint (A∪B) (S∪T) := total ▸ sep
    have mix : Disjoint (A∪S) (B∪T) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨ab,dc.mono subset_union_left subset_union_right⟩,
       disjoint_union_right.mpr ⟨dc.symm.mono subset_union_left subset_union_right,st⟩⟩
    have j : (A∪S)∪(B∪T)=univ := by rw [←j']; ac_rfl
    have volume (X : Finset V) : (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card :=
      FiveHighParts.induced_volume G X
    rw [loss_by_sides,complement A S B T mix j,volume_union G A S (dc.mono subset_union_left subset_union_left),
      volume_union G B T (dc.mono subset_union_right subset_union_right),independent_zero G A (free u),
      independent_zero G B (free v),volume,volume]
    change _+2*count S A+(_+2*count T B)=_
    omega
  have tally (i : V) : (mask G (A∪B) i).card+(mask G F i).card+(8-G.degree i)=8 := by
    have h := mask_add G i (A∪B) F (show Disjoint (A∪B) F from disjoint_compl_right)
    rw [show (A∪B)∪F=univ from union_compl _] at h
    have eq : (mask G univ i).card=G.degree i := by simp [mask]
    have := cap i
    omega
  have sum := sum_congr (s₁:=F) rfl fun i _ => tally i
  have v : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,v,sum_const,fc,Nat.nsmul_eq_mul] at sum
  have partition : (∑ i∈F,(mask G (A∪B) i).card)=count P A+count Q B+(count Q A+count P B) := by
    rw [←join,sum_union pq]
    simp only [mask_add G _ A B ab,sum_add_distrib]
    change (count P A+count P B)+(count Q A+count Q B)=_
    omega
  rw [partition] at sum
  change count P A+count Q B+(count Q A+count P B)+2*e+d=8*8 at sum
  have cp := cost P Q pq rfl
  have cq := cost Q P pq.symm (union_comm ..)
  dsimp only [m]
  rw [cp,cq]
  dsimp only [k]
  by_cases first : count P A+count Q B≤count Q A+count P B
  · rw [Nat.dist_eq_sub_of_le first]; omega
  · rw [Nat.dist_eq_sub_of_le_right (le_of_not_ge first)]; omega

#print axioms adjacent_sevens_orientation_identity

/-- Add an arbitrary set T of nonneighbors to the neighborhood of x. Edges
inside T and common neighbors of x and a vertex of T are counted separately.
The complement deficit records the exact loss even at the equality threshold. -/
private theorem augment (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ z,G.degree z≤8) (x : V) (T : Finset V)
    (dis : Disjoint (G.neighborFinset x) T) :
    let N := G.neighborFinset x
    let S := N∪T
    let d := ∑ i∈Sᶜ,(8-G.degree i)
    lossOn G univ (fun z => decide (z∈S))+16*(G.degree x+T.card)+2*d =
      180+4*((G.induce (T:Set V)).edgeFinset.card+(∑ i∈T,(G.neighborFinset i∩N).card)) := by
  classical
  intro N S d
  have digits (W : Finset V) : (∑ z∈W,(8-G.degree z))+(∑ z∈W,G.degree z)=W.card*8 := by
    rw [←sum_add_distrib,sum_congr rfl (fun z _ => Nat.sub_add_cancel (cap z)),sum_const,Nat.nsmul_eq_mul]
  have whole := digits univ
  rw [card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at whole
  have spl := sum_add_sum_compl S (fun z => 8-G.degree z)
  have tally := digits S
  have sc : S.card=G.degree x+T.card := by rw [show S=N∪T from rfl,card_union_of_disjoint dis]; simp
  rw [sc] at tally
  have cut := general_cut G S
  rw [mass] at cut
  have part (z) : (G.neighborFinset z\S).card+(mask G S z).card=G.degree z := by
    simp [mask,card_sdiff_add_card_inter]
  have cross := sum_congr (s₁:=S) rfl fun z _ => part z
  rw [sum_add_distrib] at cross
  have nFree : Independent G N := fun i im j jm => neighbor_independent G ht x i j im jm
  have inner := volume_union G N T dis
  have vt : (∑ z∈T,(mask G T z).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
  rw [independent_zero G N nFree,vt] at inner
  change (∑ z∈S,(mask G S z).card)=0+_+_ at inner
  change (∑ z∈S,(8-G.degree z))+d=_ at spl
  change _ = 180+4*((G.induce (T:Set V)).edgeFinset.card+∑ i∈T,(mask G N i).card)
  omega

private theorem pair_edges {u v : V} (uv : G.Adj u v) : (G.induce (↑({u,v}:Finset V):Set V)).edgeFinset.card=1 := by
  classical
  have h := FiveHighParts.induced_volume G ({u,v}:Finset V)
  change (∑ i∈({u,v}:Finset V),(mask G {u,v} i).card)=2*_ at h
  have a : mask G {u,v} u={v} := by ext; simp [mask,uv]
  have b : mask G {u,v} v={u} := by ext; simp [mask,uv.symm]
  rw [sum_pair uv.ne,a,b,card_singleton,card_singleton] at h
  omega

private theorem pair_count (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v) (x : V) :
    (∑ i∈({u,v}:Finset V),(G.neighborFinset i∩G.neighborFinset x).card)+
    (mask G (G.neighborFinset u∪G.neighborFinset v)ᶜ x).card=G.degree x := by
  classical
  have ab : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by simpa [mask] using mask_disjoint G ht univ uv
  let W := G.neighborFinset u∪G.neighborFinset v
  have parts := mask_add G x W Wᶜ disjoint_compl_right
  rw [union_compl] at parts
  have halves := mask_add G x _ _ ab
  rw [sum_pair uv.ne,inter_comm (G.neighborFinset u) (G.neighborFinset x),inter_comm (G.neighborFinset v) (G.neighborFinset x)]
  change (mask G (G.neighborFinset u) x).card+(mask G (G.neighborFinset v) x).card+_=_
  rw [←halves,←parts]; simp [mask]

/-- A vertex with at least six neighbors among the common nonneighbors of
any edge supplies an explicit global cut with at most sixteen deletions. -/
theorem residual_sixteen_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ x∈F,6≤(G.neighborFinset x∩F).card →
      lossOn G univ (fun z => decide (z∈G.neighborFinset x∪{u,v}))≤32 := by
  classical
  intro F x xm six
  obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xm
  have touch {p q : V} (pq : G.Adj p q) (px : ¬G.Adj p x) (qx : ¬G.Adj q x) : 1≤(G.neighborFinset p∩G.neighborFinset x).card := by
    have ne : p≠x := fun eq => qx (eq ▸ pq.symm)
    obtain ⟨y,py,xy⟩ := ResidualSupports.common_neighbor G sat ne px
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr py,(G.mem_neighborFinset _ _).mpr xy⟩⟩
  have a := touch uv ux vx
  have b := touch uv.symm vx ux
  have counts := pair_count G sat.prop uv x
  rw [sum_pair uv.ne] at counts
  change _+(G.neighborFinset x∩F).card=G.degree x at counts
  have dis : Disjoint (G.neighborFinset x) ({u,v}:Finset V) := by simp [disjoint_insert_right,ux,vx,G.adj_comm x u,G.adj_comm x v]
  have h := augment G sat.prop order mass cap x {u,v} dis
  dsimp only at h
  rw [card_pair uv.ne,pair_edges G uv,sum_pair uv.ne] at h
  have bound := cap x
  omega

#print axioms residual_sixteen_cut_86

/-- If the global cut fails, every triple of low-codegree nonneighbors
of a full vertex spans exactly two edges; all remaining degree deficit
is confined to the chosen neighborhood and that triple. -/
private theorem small_triple (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ z,G.degree z≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) {x : V} (dx : G.degree x=8) (T : Finset V)
    (three : T.card=3) (sub : T⊆(G.neighborFinset x)ᶜ.filter (fun y => (G.neighborFinset y∩G.neighborFinset x).card≤2)) :
    (G.induce (T:Set V)).edgeFinset.card=2 ∧
      ∀ y∉G.neighborFinset x∪T,G.degree y=8 := by
  classical
  let N := G.neighborFinset x
  have dis : Disjoint N T := Finset.disjoint_left.mpr fun _ nm tm => mem_compl.mp (mem_filter.mp (sub tm)).1 nm
  have h := augment G ht order mass cap x T dis
  dsimp only at h
  rw [dx,three] at h
  have failed : 34<lossOn G univ (fun z => decide (z∈N∪T)) := Nat.lt_of_not_ge (fun le => bad ⟨_,le⟩)
  have sum := sum_le_sum (fun i (im : i∈T) => (mem_filter.mp (sub im)).2)
  rw [sum_const,three,Nat.nsmul_eq_mul] at sum
  have upper := three_internal G ht T three
  have vol : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
  rw [vol] at upper
  change (lossOn G univ fun z => decide (z∈N∪T))+16*(8+3)+2*(∑ i∈(N∪T)ᶜ,(8-G.degree i))=180+4*(_+_) at h
  have zero : (∑ i∈(N∪T)ᶜ,(8-G.degree i))=0 := by omega
  refine ⟨by omega,?_⟩
  intro y ym
  have q := sum_eq_zero_iff.mp zero y (mem_compl.mpr ym)
  have := cap y
  omega

/-- Among nonneighbors of any full vertex, at most four vertices have
at most two common neighbors with it. At equality those four induce a
4-cycle and all degree deficits lie in the full vertex's neighborhood. -/
theorem full_vertex_low_codegrees_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ z,G.degree z≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) {x : V} (dx : G.degree x=8) :
    let N := G.neighborFinset x
    let L := Nᶜ.filter (fun y => (G.neighborFinset y∩N).card≤2)
    L.card≤4 ∧ (L.card=4 →
      (∀ a∈L,(G.neighborFinset a∩L).card=2) ∧ (∀ y∉N,G.degree y=8)) := by
  classical
  intro N L
  have triple (T : Finset V) (three : T.card=3) (sub : T⊆L) := small_triple G ht order mass cap bad dx T three sub
  have degreeBounds (a : V) (am : a∈L) :
      (mask G L a).card≤2 ∧ (L.erase a\G.neighborFinset a).card≤1 := by
    constructor
    · by_contra! hi
      obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show 3≤(mask G L a).card by omega)
      have ind : Independent G T := fun i im j jm => neighbor_independent G ht a i j (mem_inter.mp (sub im)).1 (mem_inter.mp (sub jm)).1
      have vol : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
      rw [independent_zero G T ind,(triple T tc (sub.trans inter_subset_right)).1] at vol
      omega
    · by_contra! hi
      obtain ⟨P,sub,pc⟩ := exists_subset_card_eq (show 2≤(L.erase a\G.neighborFinset a).card by omega)
      have notAdj (i) (im : i∈P) := (mem_sdiff.mp (sub im)).2
      have fresh : a∉P := fun im => (mem_erase.mp (mem_sdiff.mp (sub im)).1).1 rfl
      have ps : P⊆L := fun i im => (mem_erase.mp (mem_sdiff.mp (sub im)).1).2
      let T := P∪{a}
      have tc : T.card=3 := by simp [T,card_insert_of_notMem fresh,pc]
      have count := (triple T tc (union_subset ps (singleton_subset_iff.mpr am))).1
      have internal := volume_union G P {a} (disjoint_singleton_right.mpr fresh)
      have ia : Independent G {a} := fun i im j jm ij => ij.ne ((mem_singleton.mp im).trans (mem_singleton.mp jm).symm)
      have empty : mask G P a=∅ := eq_empty_iff_forall_notMem.mpr fun i im => notAdj i (mem_inter.mp im).2 (mem_inter.mp im).1
      have vp : (∑ i∈P,(mask G P i).card)=2*(G.induce (P:Set V)).edgeFinset.card := FiveHighParts.induced_volume G P
      have vt : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
      change (∑ i∈T,(mask G T i).card)=_ at internal
      rw [vt,count,vp,independent_zero G {a} ia,sum_singleton,empty,card_empty] at internal
      have bound : (G.induce (P:Set V)).edgeFinset.card≤1 := by
        have h := (G.induce (P:Set V)).card_edgeFinset_le_card_choose_two
        simpa [pc] using h
      omega
  have split (a) (am : a∈L) : (mask G L a).card+(L.erase a\G.neighborFinset a).card+1=L.card := by
    have eq : G.neighborFinset a∩L.erase a=mask G L a := by
      ext i; simp only [mem_inter,mem_erase,mask,G.mem_neighborFinset]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
    have h := card_sdiff_add_card_inter (L.erase a) (G.neighborFinset a)
    rw [inter_comm,eq,card_erase_of_mem am] at h
    have pos := card_pos.mpr (show L.Nonempty from ⟨a,am⟩)
    omega
  constructor
  · by_contra! hi
    obtain ⟨a,am⟩ := card_pos.mp (show 0<L.card by omega)
    have := degreeBounds a am
    have := split a am
    omega
  · intro lc
    refine ⟨fun a am => ?_,fun y ym => ?_⟩
    · have := degreeBounds a am
      have := split a am
      change (mask G L a).card=2
      omega
    · have room : 3≤(L.erase y).card := by
        by_cases mem : y∈L
        · rw [card_erase_of_mem mem,lc]
        · rw [erase_eq_of_notMem mem,lc]; decide
      obtain ⟨T,sub,tc⟩ := exists_subset_card_eq room
      exact (triple T tc (sub.trans (erase_subset ..))).2 y (fun h => (mem_union.mp h).elim ym (fun m => (mem_erase.mp (sub m)).1 rfl))

#print axioms full_vertex_low_codegrees_86

/-- At five residual neighbors, a full vertex either gives the desired
cut or every vertex off its neighborhood and the root pair is full. Each
remaining residual nonneighbor then shares at least four neighbors with it. -/
theorem five_neighbor_obstruction_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ z,G.degree z≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ x∈F,G.degree x=8 → (G.neighborFinset x∩F).card=5 →
      let N := G.neighborFinset x
      let S := N∪{u,v}
      lossOn G univ (fun z => decide (z∈S))=36 ∧
      (∀ y∉S,G.degree y=8) ∧ (∀ y∈F\N,4≤(G.neighborFinset y∩N).card) := by
  classical
  intro F x xm dx five N S
  obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xm
  have dis : Disjoint N ({u,v}:Finset V) := by simp [N,disjoint_insert_right,ux,vx,G.adj_comm x u,G.adj_comm x v]
  have h := augment G ht order mass cap x {u,v} dis
  have counts := pair_count G ht uv x
  change _+(G.neighborFinset x∩F).card=G.degree x at counts
  rw [five,dx] at counts
  dsimp only at h
  rw [card_pair uv.ne,pair_edges G uv,dx] at h
  change (lossOn G univ fun z => decide (z∈S))+16*(8+2)+2*(∑ y∈Sᶜ,(8-G.degree y))=180+4*(1+_) at h
  have far : 34<lossOn G univ (fun z => decide (z∈S)) := Nat.lt_of_not_ge (fun le => bad ⟨_,le⟩)
  have tight : lossOn G univ (fun z => decide (z∈S))=36 := by omega
  have zero : (∑ y∈Sᶜ,(8-G.degree y))=0 := by omega
  have full (y) (ym : y∉S) : G.degree y=8 := by
    have z := sum_eq_zero_iff.mp zero y (mem_compl.mpr ym)
    have := cap y
    omega
  refine ⟨tight,full,?_⟩
  intro y ym
  obtain ⟨yf,yn⟩ := mem_sdiff.mp ym
  obtain ⟨uy,vy⟩ : ¬G.Adj u y ∧ ¬G.Adj v y := by simpa [F] using yf
  have yr : y∉({u,v}:Finset V) := by
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact vy uv.symm
    · exact uy uv
  have ys : y∉S := fun m => (mem_union.mp m).elim yn yr
  have step := tight_single G bad (W:=S) tight.le ys
  have empty : mask G {u,v} y=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z zm
    have yz := ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1).symm
    rcases mem_insert.mp (mem_inter.mp zm).2 with eq|eq
    · exact uy (eq ▸ yz)
    · exact vy ((mem_singleton.mp eq) ▸ yz)
  change _≤2*(mask G (N∪{u,v}) y).card at step
  rw [mask_add G y N {u,v} dis,empty,card_empty,full y ys] at step
  change 4≤(mask G N y).card
  omega

#print axioms five_neighbor_obstruction_86

/-- In the open twelve-edge case a residual partition losing at most one
edge is available. If the global cut fails, the two possible losses of
boundary edges differ by at most 4+2k minus the residual deficit. -/
theorem adjacent_sevens_twelve_balance_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    let count (X Y : Finset V) := ∑ i∈X,(G.neighborFinset i∩Y).card
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      let k := (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card
      k≤1 ∧ (∑ i∈F,(8-G.degree i))+Nat.dist (count P A+count Q B) (count Q A+count P B)≤4+2*k := by
  classical
  intro A B F count size
  obtain ⟨P,Q,join,dis,small⟩ := PentagonTwelve.adjacent_sevens_twelve_one_edge_partition_86 G sat order mass cap uv du dv size
  refine ⟨P,Q,join,dis,small,?_⟩
  have identity := adjacent_sevens_orientation_identity G sat.prop order cap uv du dv P Q join dis
  let c (X : Finset V) := fun z => decide (z∈A∪X)
  have evenLoss (W : Finset V) : 36≤lossOn G univ (fun z => decide (z∈W)) := by
    have far : 34<lossOn G univ (fun z => decide (z∈W)) := Nat.lt_of_not_ge (fun le => bad ⟨_,le⟩)
    have h := general_cut G W
    omega
  have lower : 36≤min (lossOn G univ (c P)) (lossOn G univ (c Q)) := le_min (evenLoss _) (evenLoss _)
  change min (lossOn G univ (c P)) (lossOn G univ (c Q))+2*(G.induce (F:Set V)).edgeFinset.card+
    (∑ i∈F,(8-G.degree i))+Nat.dist (count P A+count Q B) (count Q A+count P B)=_ at identity
  rw [size] at identity
  omega

#print axioms adjacent_sevens_twelve_balance_86

private theorem cover_count (F I : Finset V) (sub : I⊆F) (free : Independent G I) :
    let W := F\I
    (G.induce (F:Set V)).edgeFinset.card=(G.induce (W:Set V)).edgeFinset.card+(∑ i∈I,(mask G W i).card) ∧
    (G.induce (F:Set V)).edgeFinset.card≤∑ w∈W,(mask G F w).card := by
  classical
  intro W
  have sep : Disjoint W I := disjoint_sdiff.symm
  have join : W∪I=F := sdiff_union_of_subset sub
  have split := volume_union G W I sep
  have vol (X : Finset V) : (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card := FiveHighParts.induced_volume G X
  rw [join,vol,vol,independent_zero G I free] at split
  have rows : (∑ w∈W,(mask G F w).card)=2*(G.induce (W:Set V)).edgeFinset.card+(∑ i∈I,(mask G W i).card) := by
    simp_rw [←join,mask_add G _ W I sep,sum_add_distrib,vol,internal_sum G W I]
  omega

/-- At twelve edges, an independent five-set either gives a bipartition
with sides five and three, or there is a sixteen-deletion cut on the whole
graph. Thus every nonbipartite obstruction has independence number four. -/
theorem adjacent_sevens_twelve_five_set_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ I⊆F,I.card=5 → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
      (∀ p∈F\I,∀ q∈F\I,¬G.Adj p q) ∨ ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size I sub five free
  by_cases done : ∃ c : V → Bool,lossOn G univ c≤32
  · exact Or.inr done
  left
  let W := F\I
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have wc : W.card=3 := by rw [card_sdiff_of_subset sub,fc,five]
  have limit (a) (am : a∈F) : (mask G F a).card≤5 := by
    by_contra! high
    exact done ⟨_,residual_sixteen_cut_86 G sat order mass cap uv a am high⟩
  have no_six (J : Finset V) (jf : J⊆F) (six : J.card=6) (ij : Independent G J) : False := by
    have cover := (cover_count G F J jf ij).2
    have h := sum_le_sum (s:=F\J) (fun w wm => limit w (mem_sdiff.mp wm).1)
    rw [sum_const,card_sdiff_of_subset jf,fc,six,Nat.nsmul_eq_mul] at h
    omega
  intro p pm q qm pq
  have capW (i : V) : (mask G W i).card≤2 := by
    have strict : mask G W i≠W := by
      intro eq
      have n (z) (zm : z∈W) : z∈G.neighborFinset i := (mem_inter.mp (eq.symm ▸ zm : z∈mask G W i)).1
      exact neighbor_independent G sat.prop i p q (n p pm) (n q qm) pq
    have lt := card_lt_card (ssubset_of_subset_of_ne inter_subset_right strict)
    change (mask G W i).card<W.card at lt
    omega
  have c := (cover_count G F I sub free).1
  change (G.induce (F:Set V)).edgeFinset.card=(G.induce (W:Set V)).edgeFinset.card+(∑ i∈I,(mask G W i).card) at c
  have vol : (∑ w∈W,(mask G W w).card)=2*(G.induce (W:Set V)).edgeFinset.card := FiveHighParts.induced_volume G W
  have tri := three_internal G sat.prop W wc
  have lim := sum_le_sum (s:=I) (fun i _ => capW i)
  rw [sum_const,five,Nat.nsmul_eq_mul] at lim
  have tally : (∑ i∈I,(mask G W i).card)=10 := by omega
  have every : ∀ i∈I,(mask G W i).card=2 := (sum_eq_sum_iff_of_le (fun i (_ : i∈I) => capW i)).mp (by simpa [five] using tally)
  have center : ∃ b∈W,(mask G W b).card=2 := by
    by_contra! no
    have h := sum_le_sum (s:=W) (fun b bm => show (mask G W b).card≤1 by have := capW b; have := no b bm; omega)
    rw [sum_const,wc,Nat.nsmul_eq_mul] at h
    omega
  obtain ⟨b,bw,deg⟩ := center
  have lonely (i) (im : i∈I) : ¬G.Adj b i := by
    intro bi
    have dis := mask_disjoint G sat.prop W bi
    have h := card_le_card (show mask G W b∪mask G W i⊆W from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,deg,every i im,wc] at h
    omega
  have bf := (mem_sdiff.mp bw).1
  have bn := (mem_sdiff.mp bw).2
  apply no_six (insert b I) (insert_subset bf sub) (by rw [card_insert_of_notMem bn,five])
  intro i im j jm ij
  rcases mem_insert.mp im with rfl|ii <;> rcases mem_insert.mp jm with rfl|jj
  · exact ij.ne rfl
  · exact lonely _ jj ij
  · exact lonely _ ii ij.symm
  · exact free _ ii _ jj ij

#print axioms adjacent_sevens_twelve_five_set_86
end AttachmentCut
end Erdos23AdjacentNine
