import NineRim

/-! Build a whole-graph cut from the neighbourhood of a residual vertex,
the two roots and a residual vertex with no common residual neighbour. -/
open SimpleGraph Finset
namespace Erdos23AdjacentNine.SmallCover
open private mask mask_add mask_disjoint residual_edge_frame internal_sum volume_union neighbor_independent
  independent_zero FiveHighParts.induced_volume from AdjacentNine
open private AttachmentCut.augment AttachmentCut.pair_edges from AttachmentCut
open private ResidualSupports.common_neighbor from Support13
open private FullCycle.nonroot_budget from FullCycle
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem parts (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v) (x : V) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    (mask G A x).card+(mask G B x).card+(mask G (A∪B)ᶜ x).card=G.degree x := by
  classical
  intro A B
  have dis : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  rw [←mask_add G x A B dis,←mask_add G x (A∪B) (A∪B)ᶜ disjoint_compl_right,union_compl]
  simp [mask]

private theorem cut_count (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v p q : V} (uv : G.Adj u v) (pq : p≠q) (gap : ¬G.Adj p q) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    p∈F → q∈F →
    let N := G.neighborFinset p
    let W := N∪insert q {u,v}
    lossOn G univ (fun z => decide (z∈W))+16*(G.degree p+3)+2*(8-G.degree p)+4*(mask G F p).card ≤
      184+4*(G.degree p+(G.neighborFinset q∩N).card) := by
  classical
  intro F pf qf N W
  obtain ⟨up,vp⟩ : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
  obtain ⟨uq,vq⟩ : ¬G.Adj u q ∧ ¬G.Adj v q := by simpa [F] using qf
  have nonroot (x : V) (hx : x∈F) : x∉({u,v}:Finset V) := by
    obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using hx
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact vx uv.symm
    · exact ux uv
  have dn : Disjoint N (insert q {u,v}) := by
    simp [N,disjoint_insert_right,gap,G.adj_comm p u,G.adj_comm p v,up,vp]
  have value := AttachmentCut.augment G sat.prop order mass cap p (insert q {u,v}) dn
  dsimp only at value
  have emp : mask G {u,v} q=∅ := by
    ext z
    simp only [mask,mem_inter,mem_neighborFinset,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨h,rfl|rfl⟩
    · exact uq h.symm
    · exact vq h.symm
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*(G.induce (T:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G T
  have di : Disjoint ({u,v}:Finset V) {q} := disjoint_singleton_right.mpr (nonroot q qf)
  have inside := volume_union G {u,v} {q} di
  rw [vol,vol,AttachmentCut.pair_edges G uv,independent_zero G {q} (by intro i hi j hj; rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _),
    sum_singleton,emp,card_empty] at inside
  have join : ({u,v}:Finset V)∪{q}=insert q {u,v} := by rw [union_comm,singleton_union]
  rw [join] at inside
  have ec : (G.induce (↑(insert q {u,v}:Finset V):Set V)).edgeFinset.card=1 := by omega
  rw [ec,card_insert_of_notMem (nonroot q qf),card_pair uv.ne,sum_insert (nonroot q qf),sum_pair uv.ne] at value
  have sums := parts G sat.prop uv p
  change _+_+(mask G F p).card=_ at sums
  simp only [mask,inter_comm (G.neighborFinset p)] at sums
  have outside : p∈Wᶜ := by
    exact mem_compl.mpr (fun h => (mem_union.mp h).elim (fun n => G.loopless.irrefl p ((G.mem_neighborFinset _ _).mp n)) (fun n => (nonroot p pf) ((mem_insert.mp n).resolve_left pq)))
  have d := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) outside
  change lossOn G univ (fun z => decide (z∈W))+16*(G.degree p+(2+1))+2*(∑ z∈Wᶜ,(8-G.degree z))=
    180+4*(1+((G.neighborFinset q∩N).card+((G.neighborFinset u∩N).card+(G.neighborFinset v∩N).card))) at value
  change (G.neighborFinset u∩N).card+(G.neighborFinset v∩N).card+(F∩N).card=_ at sums
  change _+_+_+4*(N∩F).card≤_
  rw [inter_comm N F]
  omega

-- Every neighbour of p misses the five residual neighbours of p. If two
-- such vertices, one on each root side, both see q, they bound both
-- pieces of q's degree. The two units of nonroot deficit pay for all
-- three degree estimates together.
private theorem no_double (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v p q : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (pq : p≠q) (dp : G.degree p=7) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    p∈F → q∈F → 5≤(mask G F p).card → (mask G F q).card≤2 →
    (∀ z∈G.neighborFinset p\F,G.Adj q z) → False := by
  classical
  intro A B F pf qf five low both
  have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F,A,B] using pf
  have qn : ¬G.Adj u q ∧ ¬G.Adj v q := by simpa [F,A,B] using qf
  have pu : p≠u := by rintro rfl; exact pn.2 uv.symm
  have pv : p≠v := by rintro rfl; exact pn.1 uv
  have qu : q≠u := by rintro rfl; exact qn.2 uv.symm
  have qv : q≠v := by rintro rfl; exact qn.1 uv
  obtain ⟨a,ua,pa⟩ := ResidualSupports.common_neighbor G sat pu.symm pn.1
  obtain ⟨b,vb,pb⟩ := ResidualSupports.common_neighbor G sat pv.symm pn.2
  have am : a∈A := (G.mem_neighborFinset _ _).mpr ua
  have bm : b∈B := (G.mem_neighborFinset _ _).mpr vb
  have af : a∉F := fun h => mem_compl.mp h (mem_union_left _ am)
  have bf : b∉F := fun h => mem_compl.mp h (mem_union_right _ bm)
  have qa := both a (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr pa,af⟩)
  have qb := both b (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr pb,bf⟩)
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have packing (S : Finset V) {x y : V} (xy : G.Adj x y) :
      (mask G S x).card+(mask G S y).card≤S.card := by
    rw [←card_union_of_disjoint (mask_disjoint G sat.prop S xy)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have width {z : V} (pz : G.Adj p z) : (mask G F z).card≤3 := by
    have := packing F pz
    omega
  have same {r z : V} (rz : G.Adj r z) : mask G (G.neighborFinset r) z=∅ := by
    simpa [mask,inter_comm] using (Finset.disjoint_iff_inter_eq_empty.mp (show Disjoint (G.neighborFinset r) (G.neighborFinset z) by
      simpa [mask] using mask_disjoint G sat.prop univ rz))
  have va := parts G sat.prop uv a
  have vb' := parts G sat.prop uv b
  change (mask G A a).card+(mask G B a).card+(mask G F a).card=_ at va
  change (mask G A b).card+(mask G B b).card+(mask G F b).card=_ at vb'
  rw [show mask G A a=∅ from same ua,card_empty,zero_add] at va
  rw [show mask G B b=∅ from same vb,card_empty,add_zero] at vb'
  have ba := packing B qa
  have ab := packing A qb
  have ac : A.card=7 := by simpa [A] using du
  have bc : B.card=7 := by simpa [B] using dv
  have wa := width pa
  have wb := width pb
  have tally := parts G sat.prop uv q
  change (mask G A q).card+(mask G B q).card+(mask G F q).card=G.degree q at tally
  have sideDis : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have a_ne_b : a≠b := fun h => Finset.disjoint_left.mp sideDis am (h ▸ bm)
  have au := ua.ne.symm
  have bv := vb.ne.symm
  have av : a≠v := fun h => pn.2 (h ▸ pa.symm)
  have bu : b≠u := fun h => pn.1 (h ▸ pb.symm)
  have d := FullCycle.nonroot_budget G order mass cap uv du dv {a,b,p,q} (by
    simp [au,av,bu,bv,pu,pv,qu,qv])
  rw [sum_insert (by simp [a_ne_b,pa.ne.symm,qa.ne.symm]),sum_insert (by simp [pb.ne.symm,qb.ne.symm]),sum_pair pq] at d
  have ha := cap a
  have hb := cap b
  have hq := cap q
  omega

/-- A missing residual pair with no common residual neighbour and residual
degrees at least five and at most two gives a seventeen-deletion cut. -/
theorem adjacent_sevens_sparse_pair_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ p∈F,∀ q∈F,p≠q → ¬G.Adj p q →
      5≤(G.neighborFinset p∩F).card → (G.neighborFinset q∩F).card≤2 →
      (∀ z∈F,G.Adj p z → ¬G.Adj q z) → ∃ c : V → Bool,lossOn G univ c≤(if G.degree p=8 then 32 else 34) := by
  classical
  intro F p pf q qf pq gap five low apart
  by_contra bad
  let N := G.neighborFinset p
  let K := G.neighborFinset q∩N
  have sub : K⊆N\F := by
    intro z zm
    obtain ⟨qz,pz⟩ := mem_inter.mp zm
    exact mem_sdiff.mpr ⟨pz,fun zf => apart z zf ((G.mem_neighborFinset _ _).mp pz) ((G.mem_neighborFinset _ _).mp qz)⟩
  have size : (N\F).card+(N∩F).card=G.degree p := by simp [N,card_sdiff_add_card_inter]
  have kmax := card_le_card sub
  have count := cut_count G sat order mass cap uv pq gap pf qf
  let c (z : V) := decide (z∈N∪insert q {u,v})
  change lossOn G univ c+16*(G.degree p+3)+2*(8-G.degree p)+4*(N∩F).card≤184+4*(G.degree p+K.card) at count
  change 5≤(N∩F).card at five
  have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
  have pu : u≠p := by rintro rfl; exact pn.2 uv.symm
  have pv : v≠p := by rintro rfl; exact pn.1 uv
  obtain ⟨a,ua,pa⟩ := ResidualSupports.common_neighbor G sat pu pn.1
  obtain ⟨b,vb,pb⟩ := ResidualSupports.common_neighbor G sat pv pn.2
  have sides : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by simpa [mask] using mask_disjoint G sat.prop univ uv
  have ne : a≠b := fun h => Finset.disjoint_left.mp sides ((G.mem_neighborFinset _ _).mpr ua) ((G.mem_neighborFinset _ _).mpr (h ▸ vb))
  have hits : ({a,b}:Finset V)⊆N\F := by
    intro z zm
    rcases mem_insert.mp zm with rfl|hz
    · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr pa,fun h => mem_compl.mp h (mem_union_left _ ((G.mem_neighborFinset _ _).mpr ua))⟩
    · rw [mem_singleton.mp hz]
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr pb,fun h => mem_compl.mp h (mem_union_right _ ((G.mem_neighborFinset _ _).mpr vb))⟩
  have lower := card_le_card hits
  rw [card_pair ne] at lower
  have bound := cap p
  by_cases high : G.degree p=8
  · exact bad ⟨c,by rw [if_pos high]; omega⟩
  have far : 34<lossOn G univ c := Nat.lt_of_not_ge (fun h => bad ⟨c, by simpa [high] using h⟩)
  have dp : G.degree p=7 := by omega
  have full : K=N\F := eq_of_subset_of_card_le sub (by omega)
  apply no_double G sat order mass cap uv du dv pq dp pf qf five low
  intro z zm
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (show z∈K from full ▸ zm)).1

#print axioms adjacent_sevens_sparse_pair_cut_86

/-- Five neighbours in an independent residual six-set suffice for a cut
of the entire graph. A centre of ambient degree eight saves one more edge. -/
theorem adjacent_sevens_six_independent_hub_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,6≤I.card → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    ∀ p∈F,5≤(G.neighborFinset p∩I).card →
      ∃ c : V → Bool,lossOn G univ c≤(if G.degree p=8 then 32 else 34) := by
  classical
  intro F I sub six free p pf five
  by_cases high : 6≤(G.neighborFinset p∩F).card
  · have cut := AttachmentCut.residual_sixteen_cut_86 G sat order mass cap uv p pf high
    exact ⟨_,cut.trans (by split <;> decide)⟩
  let N := G.neighborFinset p
  have inc : N∩I⊆N∩F := inter_subset_inter_left sub
  have same : N∩I=N∩F := eq_of_subset_of_card_le inc (by change 5≤(N∩I).card at five; change ¬6≤(N∩F).card at high; omega)
  have small : (N∩I).card≤5 := by rw [same]; exact Nat.le_of_lt_succ (Nat.lt_of_not_ge high)
  have missing : (I\N).Nonempty := by
    apply card_pos.mp
    have tally := card_sdiff_add_card_inter I N
    rw [inter_comm I N] at tally
    omega
  obtain ⟨q,qe⟩ := missing
  obtain ⟨qi,qn⟩ := mem_sdiff.mp qe
  have gap : ¬G.Adj p q := fun e => qn ((G.mem_neighborFinset _ _).mpr e)
  have pi : p∉I := by
    intro hp
    have empty : N∩I=∅ := eq_empty_iff_forall_notMem.mpr (fun z h =>
      free p hp z (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
    change 5≤(N∩I).card at five
    rw [empty,card_empty] at five
    omega
  have pq : p≠q := fun e => pi (e ▸ qi)
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have smallQ : G.neighborFinset q∩F⊆F\I := fun z h =>
    mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun zi => free q qi z zi ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have low := card_le_card smallQ
  rw [card_sdiff_of_subset sub,fc] at low
  apply adjacent_sevens_sparse_pair_cut_86 G sat order mass cap uv du dv p pf q (sub qi) pq gap
    (five.trans (card_le_card inc)) (show (G.neighborFinset q∩F).card≤2 by omega)
  intro z zf pz qz
  have mem : z∈N∩F := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz,zf⟩
  exact free q qi z (mem_inter.mp (same.symm ▸ mem)).2 qz

#print axioms adjacent_sevens_six_independent_hub_cut_86

/-- In a counterexample with a proper two-by-six residual partition, the
two vertices on the short side have residual degrees three and four, or
four and four. Their sum is the complete residual edge count. -/
theorem adjacent_sevens_two_six_obstruction_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,I.card=6 → (∀ i∈I,∀ j∈I,¬G.Adj i j) →
    ∀ p q : V,p≠q → F\I={p,q} → ¬G.Adj p q →
    let a := (G.neighborFinset p∩I).card
    let b := (G.neighborFinset q∩I).card
    (G.induce (F:Set V)).edgeFinset.card=a+b ∧
      ((a=3 ∧ b=4) ∨ (a=4 ∧ b=3) ∨ (a=4 ∧ b=4)) := by
  classical
  intro bad F I sub six free p q pq pair gap a b
  let P := F\I
  have join : P∪I=F := sdiff_union_of_subset sub
  have sep : Disjoint P I := disjoint_sdiff.symm
  have pm : p∈P := by rw [show P={p,q} from pair]; exact mem_insert_self _ _
  have qm : q∈P := by rw [show P={p,q} from pair]; exact mem_insert_of_mem (mem_singleton_self _)
  have ind : ∀ i∈P,∀ j∈P,¬G.Adj i j := by
    intro i hi j hj
    simp only [P,pair,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact gap | exact fun h => gap h.symm
  have tally := volume_union G P I sep
  rw [join,show (∑ z∈F,(mask G F z).card)=2*(G.induce (F:Set V)).edgeFinset.card from FiveHighParts.induced_volume G F,
    independent_zero G P ind,independent_zero G I free] at tally
  have sym := internal_sum G P I
  rw [←sym,show P={p,q} from pair,sum_pair pq] at tally
  change 2*(G.induce (F:Set V)).edgeFinset.card=0+0+2*(a+b) at tally
  have bound (x : V) (xm : x∈P) : (G.neighborFinset x∩I).card≤4 := by
    by_contra! five
    obtain ⟨c,le⟩ := adjacent_sevens_six_independent_hub_cut_86 G sat order mass cap uv du dv I sub six.ge free x (mem_sdiff.mp xm).1 five
    exact bad ⟨c,le.trans (by split <;> decide)⟩
  have ha : a≤4 := bound p pm
  have hb : b≤4 := bound q qm
  have lo : 7≤(G.induce (F:Set V)).edgeFinset.card :=
    (NineRim.adjacent_sevens_counterexample_bipartite_86 G sat order mass cap uv du dv bad).1
  omega

#print axioms adjacent_sevens_two_six_obstruction_86
end Erdos23AdjacentNine.SmallCover
