import ResidualTree

/-! A residual vertex adjacent to the other five has two completely
determined external attachment classes. Use the resulting degree
counts to evaluate the cut given by its neighbourhood and both roots. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.HubStar
open private mask mask_add mask_disjoint Independent independent_zero volume_union general_cut from AdjacentNine
open private AttachmentCut.pair_count AttachmentCut.pair_edges from AttachmentCut
open private SixCycleCut.nonedge_common from SixCycleCut
open private FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem all_leaves (R : Finset V) (z : V) (zr : z∈R) (six : R.card=6)
    (five : (G.neighborFinset z∩R).card=5) :
    G.neighborFinset z∩R=R.erase z := by
  apply eq_of_subset_of_card_le
  · intro i im
    obtain ⟨hz,ir⟩ := mem_inter.mp im
    exact mem_erase.mpr ⟨fun h => G.loopless.irrefl _ (h ▸ (G.mem_neighborFinset _ _).mp hz),ir⟩
  · rw [card_erase_of_mem zr,six,five]

private theorem root_sizes (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v)
    (six : (G.neighborFinset u∪G.neighborFinset v)ᶜ.card=6) : G.degree u=8 ∧ G.degree v=8 := by
  have sep := mask_disjoint G ht univ uv
  simp only [mask,inter_univ] at sep
  rw [card_compl,order,card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at six
  have := cap u
  have := cap v
  omega

private theorem touches (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v z : V} (uv : G.Adj u v) (zr : z∈(G.neighborFinset u∪G.neighborFinset v)ᶜ) :
    0<(G.neighborFinset z∩G.neighborFinset u).card := by
  obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa using zr
  obtain ⟨x,zx,ux⟩ := SixCycleCut.nonedge_common G sat (fun e : z=u => vz (e ▸ uv.symm)) (fun e => uz e.symm)
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,(G.mem_neighborFinset _ _).mpr ux⟩⟩

-- A neighbour of z on either root side meets exactly z in the residual.
-- Maximality determines its adjacency to every vertex on the other side.
private theorem spoke (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    z∈R → (∀ w∈R,w≠z → G.Adj z w) →
    ∀ p∈G.neighborFinset z∩A, G.neighborFinset p=insert z (B\G.neighborFinset z) := by
  classical
  intro A B R zr star p pm
  have zp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pm).1
  have ap := (mem_inter.mp pm).2
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have only (k) (pk : G.Adj p k) (kr : k∈R) : k=z := by
    by_contra ne
    exact (Finset.disjoint_left.mp (mask_disjoint G sat.prop R zp))
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (star k kr ne),kr⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pk,kr⟩)
  have freeA (k) (pk : G.Adj p k) : k∉A := fun ka =>
    (Finset.disjoint_left.mp (mask_disjoint G sat.prop univ pk))
      (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ap).symm)
      (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ka).symm)
  ext k
  constructor
  · intro km
    have pk := (G.mem_neighborFinset _ _).mp km
    by_cases kz : k=z
    · exact mem_insert.mpr (Or.inl kz)
    · have b : k∈B := by
        by_contra nb
        exact kz (only k pk (mem_compl.mpr fun h => (mem_union.mp h).elim (freeA k pk) nb))
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨b,fun zk =>
        Finset.disjoint_left.mp (mask_disjoint G sat.prop univ zp) (by simpa [mask] using zk) (by simpa [mask] using km)⟩)
  · intro km
    rcases mem_insert.mp km with kz|other
    · exact (G.mem_neighborFinset _ _).mpr (kz ▸ zp.symm)
    obtain ⟨kb,nz⟩ := mem_sdiff.mp other
    by_contra nah
    obtain ⟨w,pw,kw⟩ := SixCycleCut.nonedge_common G sat (fun e : p=k => Finset.disjoint_left.mp sep (e ▸ ap) kb)
      (fun pk => nah ((G.mem_neighborFinset _ _).mpr pk))
    have wb : w∉B := fun wb => Finset.disjoint_left.mp (mask_disjoint G sat.prop univ kw)
      (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp kb).symm)
      (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp wb).symm)
    have wz := only w pw (mem_compl.mpr fun h => (mem_union.mp h).elim (freeA w pw) wb)
    exact nz ((G.mem_neighborFinset _ _).mpr (wz ▸ kw.symm))

-- Account for degree deficits on an arbitrary side N(z) union {u,v}.
private theorem hub_cut_count (ht : G.CliqueFree 3) (cap : ∀ i,G.degree i≤8)
    {u v z : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let S := G.neighborFinset z∪{u,v}
    z∈R → (G.neighborFinset z∩R).card=5 →
    lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2) =
      2*G.edgeFinset.card+4*(1+(G.degree z-5))+2*(∑ i∈S,(8-G.degree i)) := by
  classical
  intro R S zr five
  obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [R] using zr
  let N := G.neighborFinset z
  let T : Finset V := {u,v}
  have dis : Disjoint N T := by simp [N,T,disjoint_insert_right,uz,vz,G.adj_comm z u,G.adj_comm z v]
  have free : Independent G N := fun i im j jm e => Finset.disjoint_left.mp (mask_disjoint G ht univ e)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp im).symm)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jm).symm)
  have pair := AttachmentCut.pair_count G ht uv z
  change (∑ i∈T,(mask G N i).card)+(G.neighborFinset z∩R).card=G.degree z at pair
  rw [five] at pair
  have vol := volume_union G N T dis
  have two : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
  rw [independent_zero G N free,two,AttachmentCut.pair_edges G uv] at vol
  have size : S.card=G.degree z+2 := by change (N∪T).card=_; rw [card_union_of_disjoint dis,card_pair uv.ne,G.card_neighborFinset_eq_degree]
  have row (i : V) : 8-G.degree i+((G.neighborFinset i\S).card+(mask G S i).card)=8 := by
    dsimp only [mask]; rw [card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,Nat.sub_add_cancel (cap i)]
  have tally := sum_congr (s₁:=S) rfl fun i _ => row i
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size] at tally
  change (∑ i∈S,(mask G S i).card)=_ at vol
  have cut := general_cut G S
  omega

/-- The numbers of external attachments on both root sides are positive.
Each such attachment has degree nine minus the opposite attachment count. -/
theorem hub_attachments (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ i,G.degree i≤8) {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let P := G.neighborFinset z∩A
    let Q := G.neighborFinset z∩B
    R.card=6 → z∈R → (G.neighborFinset z∩R).card=5 →
    0<P.card ∧ 0<Q.card ∧ P.card+Q.card+5=G.degree z ∧
      (∀ p∈P,G.neighborFinset p=insert z (B\Q) ∧ G.degree p+Q.card=9) ∧
      (∀ q∈Q,G.neighborFinset q=insert z (A\P) ∧ G.degree q+P.card=9) := by
  classical
  intro A B R P Q six zr five
  have leaves := all_leaves G R z zr six five
  have star (x) (xr : x∈R) (ne : x≠z) : G.Adj z x :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (leaves ▸ mem_erase.mpr ⟨ne,xr⟩)).1
  have zrev : z∈(B∪A)ᶜ := by rwa [union_comm]
  have starrev (x) (xr : x∈(B∪A)ᶜ) := star x (by simpa only [union_comm B A] using xr)
  have pair := AttachmentCut.pair_count G sat.prop uv z
  rw [sum_pair uv.ne,inter_comm (G.neighborFinset u),inter_comm (G.neighborFinset v)] at pair
  change P.card+Q.card+(G.neighborFinset z∩R).card=G.degree z at pair
  have degrees := root_sizes G sat.prop order cap uv six
  have both (T : Finset V) (outside : z∉T) (eight : T.card=8) (p : V)
      (eq : G.neighborFinset p=insert z (T\G.neighborFinset z)) :
      G.neighborFinset p=insert z (T\(G.neighborFinset z∩T)) ∧ G.degree p+(G.neighborFinset z∩T).card=9 := by
    have del : T\(G.neighborFinset z∩T)=T\G.neighborFinset z := by ext; simp
    refine ⟨del ▸ eq,?_⟩
    have h := congrArg card eq
    rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun m => outside (mem_sdiff.mp m).1)] at h
    have bound := card_sdiff_add_card_inter T (G.neighborFinset z)
    rw [inter_comm,eight] at bound
    omega
  obtain ⟨za,zb⟩ : z∉A ∧ z∉B := by simpa [R] using zr
  refine ⟨touches G sat uv zr,touches G sat uv.symm zrev,five ▸ pair,?_,?_⟩
  · exact fun p pm => both B zb ((G.card_neighborFinset_eq_degree _).trans degrees.2) p (spoke G sat uv zr star p pm)
  · exact fun q qm => both A za ((G.card_neighborFinset_eq_degree _).trans degrees.1) q (spoke G sat uv.symm zrev starrev q qm)

#print axioms hub_attachments

private theorem hub_edges (ht : G.CliqueFree 3) (R : Finset V) (z : V) (zr : z∈R) (six : R.card=6)
    (five : (G.neighborFinset z∩R).card=5) : (G.induce (R:Set V)).edgeFinset.card=5 := by
  classical
  let L := R.erase z
  have leaves := all_leaves G R z zr six five
  change G.neighborFinset z∩R=L at leaves
  have adj (i) (im : i∈L) : i∈G.neighborFinset z := (mem_inter.mp (leaves.symm ▸ im)).1
  have free : Independent G L := fun i im j jm e => Finset.disjoint_left.mp (mask_disjoint G ht univ e)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (adj i im)).symm)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (adj j jm)).symm)
  have sing : Independent G {z} := by intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have eq := volume_union G L {z} (disjoint_singleton_right.mpr (show z∉L from notMem_erase _ _))
  have join : L∪{z}=R := by rw [union_singleton,insert_erase zr]
  have same : mask G L z=L := inter_eq_right.mpr fun i im => adj i im
  have total : (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  rw [join,independent_zero G L free,independent_zero G {z} sing,sum_singleton,same,total] at eq
  have lc : L.card=5 := leaves ▸ five
  omega

/-- With a full-degree residual hub, a cut losing at most seventeen edges
exists. In an obstruction the hub cut itself would meet this bound. -/
theorem full_hub_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → z∈R → (G.neighborFinset z∩R).card=5 → G.degree z=8 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six zr five dz
  by_contra bad
  let N := G.neighborFinset z
  let P := N∩A
  let Q := N∩B
  let L := N∩R
  let T : Finset V := {u,v}
  let S := N∪T
  let d (i : V) := 8-G.degree i
  obtain ⟨lp,lq,row,sp,sq⟩ := hub_attachments G sat order cap uv six zr five
  change P.card+Q.card+5=G.degree z at row
  have pp : 0<P.card := lp
  have qp : 0<Q.card := lq
  have fixed (X Y : Finset V) (h : ∀ x∈X,G.degree x+Y.card=9) :
      (∑ x∈X,d x)=X.card*(Y.card-1) := by
    have one (x) (xm : x∈X) : d x=Y.card-1 := by have := h x xm; dsimp only [d]; omega
    rw [sum_congr rfl one,sum_const,Nat.nsmul_eq_mul]
  have dp := fixed P Q fun p pm => (sp p pm).2
  have dq := fixed Q P fun q qm => (sq q qm).2
  have ext : (∑ x∈P,d x)+(∑ x∈Q,d x)=1 := by
    rw [dp,dq]
    rcases (show (P.card=1 ∧ Q.card=2) ∨ (P.card=2 ∧ Q.card=1) by omega) with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q]
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have pq : Disjoint P Q := ab.mono inter_subset_right inter_subset_right
  have pl : Disjoint (P∪Q) L := (show Disjoint (A∪B) R from disjoint_compl_right).mono
    (union_subset_union inter_subset_right inter_subset_right) inter_subset_right
  have join : P∪Q∪L=N := by
    ext x
    simp only [P,Q,L,R,mem_union,mem_inter,mem_compl]; tauto
  have NN := sum_union (f:=d) pl
  rw [join,sum_union pq,ext] at NN
  obtain ⟨g,ok⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  have switch := ResidualTree.switch_budget G sat.prop cap uv six bad g ok
  have bR : (∑ i∈R,d i)≤2 := by
    dsimp only at switch
    have ec := hub_edges G sat.prop R z zr six five
    change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,d i)+_ ≤ 12 at switch
    omega
  have bL := sum_le_sum_of_subset_of_nonneg (f:=d) (show L⊆R from inter_subset_right) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [R,A,B] using zr
  have dis : Disjoint N T := by simp [N,T,disjoint_insert_right,uz,vz,G.adj_comm z u,G.adj_comm z v]
  obtain ⟨du,dv⟩ := root_sizes G sat.prop order cap uv six
  have rt : (∑ i∈T,d i)=0 := by rw [show T={u,v} from rfl,sum_pair uv.ne]; simp [d,du,dv]
  have sides : (∑ i∈S,d i)≤3 := by rw [show S=N∪T from rfl,sum_union dis,rt,NN]; omega
  have global := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,order,Nat.nsmul_eq_mul] at global
  have subset := sum_le_univ_sum_of_nonneg (s:=S) (f:=d) (fun _ => Nat.zero_le _)
  have glob : (∑ i∈univ,d i)+2*G.edgeFinset.card=176 := global
  have eq := hub_cut_count G sat.prop cap uv zr five
  change lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2)=2*G.edgeFinset.card+4*(1+(G.degree z-5))+2*(∑ i∈S,d i) at eq
  apply bad
  refine ⟨fun i => decide (i∈S),?_⟩
  omega

#print axioms full_hub_cut

open private shift_into neighbor_independent from AdjacentNine

private theorem move_one (S : Finset V) (x : V) (away : x∉S) :
    lossOn G univ (fun i => decide (i∈S∪{x}))+2*G.degree x =
    lossOn G univ (fun i => decide (i∈S))+4*(mask G S x).card := by
  have ind : Independent G {x} := by intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  simpa only [sum_singleton] using shift_into G S {x} (disjoint_singleton_right.mpr away) ind

-- At 86 edges a side with at most one degree deficit suffices when the
-- hub has degree seven. A duplicate root supplies a cut directly. A
-- unique root with one deficient neighbour would require a second
-- attachment meeting this side in precisely that deficient vertex.
private theorem light_side (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → z∈R → (G.neighborFinset z∩R).card=5 → G.degree z=7 →
    (∑ i∈A,(8-G.degree i))≤1 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six zr five dz small
  by_contra bad
  let N := G.neighborFinset z
  let S := N∪{u,v}
  let d (i : V) := 8-G.degree i
  change (∑ i∈A,d i)≤1 at small
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := root_sizes G sat.prop order cap uv six
  obtain ⟨pa,pb,row,sp,sq⟩ := hub_attachments G sat order cap uv six zr five
  change (N∩A).card+(N∩B).card+5=G.degree z at row
  change 0<(N∩A).card at pa
  change 0<(N∩B).card at pb
  have ca : (N∩A).card=1 := by omega
  have cb : (N∩B).card=1 := by omega
  obtain ⟨p,ep⟩ := card_eq_one.mp ca
  obtain ⟨q,eq⟩ := card_eq_one.mp cb
  have pm : p∈N∩A := ep ▸ mem_singleton_self p
  have qm : q∈N∩B := eq ▸ mem_singleton_self q
  obtain ⟨pn,pdeg⟩ := sp p pm
  obtain ⟨qn,qdeg⟩ := sq q qm
  change G.degree p+(N∩B).card=9 at pdeg
  change G.degree q+(N∩A).card=9 at qdeg
  have dp : G.degree p=8 := by omega
  have dq : G.degree q=8 := by omega
  change G.neighborFinset p=insert z (B\(N∩B)) at pn
  change G.neighborFinset q=insert z (A\(N∩A)) at qn
  rw [ep] at qn
  rw [eq] at pn
  have leaves := all_leaves G R z zr six five
  have ec := hub_edges G sat.prop R z zr six five
  obtain ⟨g,ok⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have sw := ResidualTree.switch_budget G sat.prop cap uv six bad g ok
  change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,d i)+_≤12 at sw
  have er := sum_erase_add (s:=R) d zr
  have dd : d z=1 := by simp [d,dz]
  have low : (∑ i∈R.erase z,d i)≤1 := by omega
  obtain ⟨za,zb⟩ : z∉A ∧ z∉B := by simpa [R] using zr
  have unique (w : V) (same : G.neighborFinset w=G.neighborFinset u) : w=u := by
    by_contra wu
    have wv : w≠v := by
      intro e
      have vm : v∈G.neighborFinset w := same ▸ (G.mem_neighborFinset _ _).mpr uv
      exact G.loopless.irrefl _ (e ▸ (G.mem_neighborFinset _ _).mp vm)
    have wn : w∉N := fun m => za (show z∈G.neighborFinset u from same ▸ (show z∈G.neighborFinset w from (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm))
    have away : w∉S := fun m => ((mem_insert.mp ((mem_union.mp m).resolve_left wn)).resolve_left wu |> mem_singleton.mp |> wv)
    have equal : G.degree w=8 := by rw [←G.card_neighborFinset_eq_degree,same,G.card_neighborFinset_eq_degree,du]
    have only (i) (im : i∈S) (nr : i∉R.erase z) : d i=0 := by
      rcases mem_union.mp im with ni|roots
      · have iz : i≠z := fun e => G.loopless.irrefl _ (e ▸ (G.mem_neighborFinset _ _).mp ni)
        have iw : i∈A∪B := by by_contra h; exact nr (mem_erase.mpr ⟨iz,mem_compl.mpr h⟩)
        rcases mem_union.mp iw with ia|ib
        · have ip := mem_singleton.mp (ep ▸ (mem_inter.mpr ⟨ni,ia⟩ : i∈N∩A))
          simp [d,ip,dp]
        · have iq := mem_singleton.mp (eq ▸ (mem_inter.mpr ⟨ni,ib⟩ : i∈N∩B))
          simp [d,iq,dq]
      · rcases mem_insert.mp roots with e|e
        · simp [d,e,du]
        · simp [d,mem_singleton.mp e,dv]
    have sub := sum_subset (f:=d) (show S∩R.erase z⊆S from inter_subset_left) (fun i im out =>
      only i im (fun ir => out (mem_inter.mpr ⟨im,ir⟩)))
    have le := sum_le_sum_of_subset_of_nonneg (f:=d) (show S∩R.erase z⊆R.erase z from inter_subset_right) (fun _ _ _ => Nat.zero_le _)
    have debt : (∑ i∈S,d i)≤1 := by omega
    have cs := hub_cut_count G sat.prop cap uv zr five
    change lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2)=2*G.edgeFinset.card+4*(1+(G.degree z-5))+2*(∑ i∈S,d i) at cs
    have cross : (mask G S w).card=2 := by
      change (G.neighborFinset w∩(N∪{u,v})).card=2
      rw [same,inter_union_distrib_left,inter_comm (G.neighborFinset u) N,ep]
      have other : G.neighborFinset u∩{u,v}={v} := by ext i; simp [uv]
      rw [other]
      have pv : p≠v := fun h => zb ((G.mem_neighborFinset _ _).mpr (h ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp pm).1).symm))
      simp [pv]
    have step := move_one G S w away
    rw [equal,cross] at step
    apply bad
    exact ⟨fun i => decide (i∈S∪{w}),by omega⟩
  have az : (mask G A z).card=1 := ca
  have base := independent_identity G A (fun x xm y ym => neighbor_independent G sat.prop u x y xm ym)
  have ds := sum_congr (s₁:=A) rfl fun i _ => Nat.sub_add_cancel (cap i)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at ds
  have size : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  change (∑ i∈A,d i)+(∑ i∈A,G.degree i)=A.card*8 at ds
  have addz := move_one G A z za
  rw [az,dz] at addz
  have nonzero : 0<(∑ i∈A,d i) := by
    by_contra! zero
    apply bad
    exact ⟨fun i => decide (i∈A∪{z}),by omega⟩
  obtain ⟨l,lm,ld⟩ : ∃ l∈A,0<d l := by
    by_contra! none
    have eq0 := sum_eq_zero (s:=A) (f:=d) (fun i im => Nat.eq_zero_of_le_zero (none i im))
    omega
  have rest := sum_erase_add (s:=A) d lm
  have full (j) (jm : j∈A.erase l) : G.degree j=8 := by
    have le := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) jm
    change 8-G.degree j≤_ at le
    have := cap j
    omega
  obtain ⟨y,_,hit,_,_⟩ := exchange_obstruction_86 G sat order mass cap du lm full unique bad
  change G.neighborFinset y∩A={l} at hit
  have lp : l≠p := fun e => by simp [d,e,dp] at ld
  have lb : y∉B := by
    intro yb
    by_cases yq : y=q
    · rw [yq,qn] at hit
      have sub : A\{p}⊆({l}:Finset V) := fun i im => hit ▸ mem_inter.mpr ⟨mem_insert_of_mem im,(mem_sdiff.mp im).1⟩
      have le := card_le_card sub
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mp pm).2),card_singleton,card_singleton,size] at le
      omega
    · have yp : y∈G.neighborFinset p := pn ▸ mem_insert_of_mem (mem_sdiff.mpr ⟨yb,fun m => yq (mem_singleton.mp m)⟩)
      have pIn := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp yp).symm,(mem_inter.mp pm).2⟩
      exact lp (mem_singleton.mp (hit ▸ pIn)).symm
  have la : y∉A := fun ya => neighbor_independent G sat.prop u y l ya lm
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hit ▸ mem_singleton_self l)).1)
  have yr : y∈R := mem_compl.mpr fun m => (mem_union.mp m).elim la lb
  have yz : y≠z := by
    intro e
    subst y
    have pe : ({p}:Finset V)={l} := ep.symm.trans hit
    exact lp (singleton_inj.mp pe).symm
  have leaf (x) (xm : x∈R) (xz : x≠z) : G.neighborFinset x∩R={z} := by
    have nz (i) (ir : i∈R) (ne : i≠z) := (mem_inter.mp (leaves ▸ mem_erase.mpr ⟨ne,ir⟩)).1
    ext i
    constructor
    · intro m
      by_contra notZ
      exact Finset.disjoint_left.mp (mask_disjoint G sat.prop R ((G.mem_neighborFinset _ _).mp (nz x xm xz)))
        (mem_inter.mpr ⟨nz i (mem_inter.mp m).2 (fun e => notZ (mem_singleton.mpr e)),(mem_inter.mp m).2⟩) m
    · intro m
      obtain rfl := mem_singleton.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (nz x xm xz)).symm,zr⟩
  have yl : (G.neighborFinset y∩R).card=1 := by rw [leaf y yr yz,card_singleton]
  have dy := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨yz,yr⟩)
  change 8-G.degree y≤_ at dy
  have balance := (ResidualTree.five_edge_leaf_splits G sat order mass.ge cap uv six ec bad).1 y yr yl
  change Nat.dist (G.neighborFinset y∩A).card (G.neighborFinset y∩B).card≤3 at balance
  have split := AttachmentCut.pair_count G sat.prop uv y
  rw [sum_pair uv.ne,inter_comm (G.neighborFinset u),inter_comm (G.neighborFinset v)] at split
  change (G.neighborFinset y∩A).card+(G.neighborFinset y∩B).card+(G.neighborFinset y∩R).card=G.degree y at split
  rw [hit,card_singleton] at split balance
  simp only [Nat.dist] at balance
  omega

/-- At 86 edges every residual star on six vertices at adjacent roots
gives a bipartition of the whole graph deleting at most seventeen edges. -/
theorem five_leaf_star_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → z∈R → (G.neighborFinset z∩R).card=5 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six zr five
  by_cases dz : G.degree z=8
  · exact full_hub_cut G sat order mass.ge cap uv six zr five dz
  obtain ⟨p,q,eq,_,_⟩ := hub_attachments G sat order cap uv six zr five
  have atMost := cap z
  have seven : G.degree z=7 := by omega
  let d (i : V) := 8-G.degree i
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have allD : (∑ i∈univ,d i)=4 := by change (∑ i∈univ,(8-G.degree i))=4; omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have tally := sum_add_sum_compl (A∪B) d
  rw [sum_union sep,allD] at tally
  change (∑ i∈A,d i)+(∑ i∈B,d i)+(∑ i∈R,d i)=4 at tally
  have le := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) zr
  have zd : d z=1 := by simp [d,seven]
  by_cases small : (∑ i∈A,d i)≤1
  · exact light_side G sat order mass cap uv six zr five seven small
  · have other : (∑ i∈B,d i)≤1 := by omega
    have swap : (B∪A)ᶜ=R := by rw [union_comm B A]
    exact light_side G sat order mass cap uv.symm (swap ▸ six) (swap ▸ zr) (swap ▸ five) seven other

#print axioms five_leaf_star_cut

/-- Without the seventeen-edge cut no degree-five vertex survives
in any six-vertex residual at adjacent roots, at density 86. -/
theorem residual_degree_at_most_four (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,(G.neighborFinset z∩R).card≤4 := by
  intro R six bad z zr
  have sub : G.neighborFinset z∩R⊆R.erase z := fun i im =>
    mem_erase.mpr ⟨fun h => G.loopless.irrefl _ (h ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1),(mem_inter.mp im).2⟩
  have top := card_le_card sub
  rw [card_erase_of_mem zr,six] at top
  by_contra! large
  have five : (G.neighborFinset z∩R).card=5 := by omega
  exact bad (five_leaf_star_cut G sat order mass cap uv six zr five)

#print axioms residual_degree_at_most_four
end Erdos23AdjacentNine.HubStar
