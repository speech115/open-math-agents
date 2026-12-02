import SquareOne

/-! Two isolated vertices among six common nonneighbours spanning four edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareWide
open private mask mask_add mask_disjoint internal_sum neighbor_independent Independent
  mono loss_on_union FiveHighParts.induced_volume from AdjacentNine
open private SquareThree.alpha SquareThree.add_isolates from SquareThree
open private neighborhood_antichain from BicliqueIsolates
open private SquareIsolates.alpha_four from SquareIsolates
open private NineCover.proper from NineReroot
open private TenFlip.flip_block from TenFlip
open private HubStar.touches HubStar.root_sizes from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private SquareTwins.crossG SquareTwins.row_price SquareTwins.cross_swap SquareTwins.partner
  SquareTwins.star_volume SquareTwins.locked from SquareTwins
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem splits (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let R := (A∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∀ i∈R,G.degree i=8) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (((G.neighborFinset z∩A).card=5 ∨ (G.neighborFinset z∩A).card=6) →
    (G.neighborFinset z∩A).card=6 ∧ G.neighborFinset z=G.neighborFinset w ∧
      ∃ c : V → Bool,lossOn G univ c≤32) ∧
      ¬((G.neighborFinset z∩A).card=4 ∧ (G.neighborFinset w∩A).card=4) := by
  classical
  intro A R six four full z zr w wr zw iz iw
  have dz := full z zr
  let B := G.neighborFinset v
  let W := A∪B
  let N := G.neighborFinset z
  let X := W\N
  let F := SquareTwins.crossG G A B
  let k (i : V) := (mask G R i).card
  let d (i : V) := 8-G.degree i
  let I : Finset V := {z,w}
  let C := R\I
  let J := G.neighborFinset w
  let E := J\N
  have js : J.card=G.degree w := G.card_neighborFinset_eq_degree _
  have ns : N.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have nW : N⊆W := by
    intro n nn; by_contra h
    exact notMem_empty n (iz ▸ (mem_inter.mpr ⟨nn,mem_compl.mpr h⟩ : n∈G.neighborFinset z∩R))
  have nx : Disjoint N X := disjoint_sdiff
  have allW : N∪X=W := union_sdiff_of_subset nW
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
  have ir : I⊆R := insert_subset zr (singleton_subset_iff.mpr wr)
  have isc : I.card=2 := card_pair zw
  have cs : C.card=4 := by rw [show C=R\I from rfl,card_sdiff_of_subset ir,six,isc]
  have cr : C⊆R := sdiff_subset
  have ci : Disjoint C I := sdiff_disjoint
  have parts : C∪I=R := sdiff_union_of_subset ir
  have isin (t) (tm : t∈I) : G.neighborFinset t∩R=∅ := by
    rcases mem_insert.mp tm with rfl|e
    · exact iz
    · exact mem_singleton.mp e ▸ iw
  have off (t) (tm : t∈I) (x) (xm : x∈R) : ¬G.Adj t x := fun e => notMem_empty x
    (isin t tm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset t∩R))
  have ki (x) (xm : x∈R) : Disjoint I (mask G R x) := Finset.disjoint_left.mpr fun t tm tk =>
    off t tm x xm ((G.mem_neighborFinset _ _).mp (mem_inter.mp tk).1).symm
  have subcubic (x) (xr : x∈R) : k x≤3 := by
    by_cases xi : x∈I
    · have h : k x=0 := congrArg card (isin x xi); omega
    · have xc : x∈C := mem_sdiff.mpr ⟨xr,xi⟩
      have sub : mask G R x⊆C.erase x := fun y ym => mem_erase.mpr
        ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).ne.symm,mem_sdiff.mpr
          ⟨(mem_inter.mp ym).2,fun m => Finset.disjoint_left.mp (ki x xr) m ym⟩⟩
      have h := card_le_card sub; rw [card_erase_of_mem xc,cs] at h; exact h
  have small := SquareIsolates.alpha_four G R six four subcubic
  have ind (x) : Independent G (mask G R x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have width (x) : k x≤4 := small _ inter_subset_right (ind x)
  have bound (x) (dis : Disjoint I (mask G R x)) : k x≤2 := by
    have h := SquareThree.add_isolates G R _ I small inter_subset_right ir (ind x) dis off
    rw [isc] at h; change 2+k x≤4 at h; omega
  have regular (x) (xm : x∈C) : k x=2 := by
    have vol : (∑ r∈R,k r)=2*_ := FiveHighParts.induced_volume G R
    rw [←parts,sum_union ci,show (∑ r∈I,k r)=k z+k w from sum_pair zw,
      show k z=0 from congrArg card iz,show k w=0 from congrArg card iw] at vol
    rw [parts,four] at vol
    have h := bound x (ki x (cr xm))
    by_contra ne
    have lt := sum_lt_sum (s:=C) (f:=k) (g:=fun _ => 2) (fun r rm => bound r (ki r (cr rm))) ⟨x,xm,by omega⟩
    rw [sum_const,cs,Nat.nsmul_eq_mul] at lt; omega
  have closed (x) (xm : x∈C) : mask G R x⊆C := fun y ym =>
    mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yi => Finset.disjoint_left.mp (ki x (cr xm)) yi ym⟩
  have wW : J⊆W := by
    intro n nn; by_contra h
    exact notMem_empty n (iw ▸ (mem_inter.mpr ⟨nn,mem_compl.mpr h⟩ : n∈G.neighborFinset w∩R))
  have miss (v x : V) (vi : v∈I) (no : x∉G.neighborFinset v) : k x≤3 := by
    have h := SquareThree.add_isolates G R _ {v} small inter_subset_right (singleton_subset_iff.mpr (ir vi)) (ind x)
      (Finset.disjoint_left.mpr fun i im ik => no ((G.mem_neighborFinset _ _).mpr
        (mem_singleton.mp im ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ik).1).symm))
      (fun j jm r rm => off j (mem_singleton.mp jm ▸ vi) r rm)
    rw [card_singleton] at h; change 1+k x≤4 at h; omega
  have outer_width (x) (xm : x∈X) : k x≤3 := miss z x (mem_insert_self _ _) (mem_sdiff.mp xm).2
  have outer_narrow (x) (xm : x∈X) (nw : x∉J) : k x≤2 := by
    apply bound
    apply Finset.disjoint_left.mpr
    intro i im h
    have xi := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
    rcases mem_insert.mp im with h|h
    · exact (mem_sdiff.mp xm).2 (show x∈G.neighborFinset z from h ▸ xi)
    · exact nw (show x∈G.neighborFinset w from mem_singleton.mp h ▸ xi)
  have whole : W∪R=univ := union_compl _
  have volR : ∑ r∈R,k r=8 := by
    have e := FiveHighParts.induced_volume G R; rw [four] at e; exact e
  have row (x) : (mask G W x).card+k x+d x=8 := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [whole] at h
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap x
    dsimp only [k,d,mask]; omega
  have zero : (∑ r∈R,d r)=0 := sum_eq_zero (fun r rm => by simp [d,full r rm])
  have budget : ∑ x∈W,d x=4 := by
    have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
    have e := sum_union (f:=d) (show Disjoint W R from disjoint_compl_right)
    rw [whole,zero] at e
    dsimp only [d] at e ⊢; omega
  have price (x) (xw : x∈W) : (mask F W x).card=k x+d x := by
    have all := row x
    have onside (r) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y ym
      exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    rw [show W=A∪B from rfl,mask_add G x A B sep] at all
    rcases mem_union.mp xw with xa|xb
    · rw [onside u xa,card_empty,zero_add] at all
      have e := card_sdiff_add_card_inter B (G.neighborFinset x)
      rw [inter_comm,bc] at e
      change _+(mask G B x).card=8 at e
      rw [show mask F W x=_ from SquareTwins.row_price G sep xa]; omega
    · rw [onside v xb,card_empty,add_zero] at all
      have e := card_sdiff_add_card_inter A (G.neighborFinset x)
      rw [inter_comm,ac] at e
      change _+(mask G A x).card=8 at e
      rw [show F=SquareTwins.crossG G B A from SquareTwins.cross_swap G A B,show W=B∪A from union_comm _ _,
        SquareTwins.row_price G sep.symm xb]; omega
  let L := N∩A
  let T := N∩B
  have lt : Disjoint L T := sep.mono inter_subset_right inter_subset_right
  have cover : L∪T=N := by
    rw [show L∪T=N∩(A∪B) from (inter_union_distrib_left ..).symm,inter_eq_left.mpr nW]
  have count := congrArg card cover
  rw [card_union_of_disjoint lt,ns] at count
  have opp (v : V) (S T : Finset V) (st : Disjoint S T) (tw : T⊆W)
      (f : F=SquareTwins.crossG G S T) (x) (xm : x∈G.neighborFinset v∩S) :
      G.neighborFinset v∩T⊆mask F W x := by
    intro j jm
    refine mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr ?_,tw (mem_inter.mp jm).2⟩
    rw [f]
    exact ⟨Or.inl ⟨(mem_inter.mp xm).2,(mem_inter.mp jm).2⟩,
      fun e => Finset.disjoint_left.mp st (mem_inter.mp xm).2 (e ▸ (mem_inter.mp jm).2),
      neighbor_independent G sat.prop v x j (mem_inter.mp xm).1 (mem_inter.mp jm).1⟩
  have exW : E⊆X := fun x xm => mem_sdiff.mpr ⟨wW (mem_sdiff.mp xm).1,(mem_sdiff.mp xm).2⟩
  have Jsplit (S T : Finset V) (st : Disjoint S T) (hw : S∪T=W) :
      (J∩S).card+(J∩T).card=J.card := by
    rw [←card_union_of_disjoint (st.mono (inter_subset_right : J∩S⊆S) (inter_subset_right : J∩T⊆T)),
      ←inter_union_distrib_left,hw,inter_eq_left.mpr wW]

  have Wvol : ∑ x∈W,k x=40 := by
    have h := sum_congr (s₁:=R) rfl fun r _ => row r
    rw [sum_add_distrib,sum_add_distrib,volR,zero,sum_const,six,Nat.nsmul_eq_mul,internal_sum G R W] at h
    change (∑ x∈W,k x)+8+0=6*8 at h; omega
  have core (x) (xn : x∈N) : (x∈L → (mask F N x).card=T.card) ∧ (x∈T → (mask F N x).card=L.card) := by
    have free (y) (yn : y∈N) : ¬G.Adj x y := neighbor_independent G sat.prop z x y xn yn
    have eq (S T : Finset V) (st : Disjoint S T) (xs : x∈S) (f : F=SquareTwins.crossG G S T) : mask F N x=N∩T := by
      ext y
      simp only [mask,mem_inter,F.mem_neighborFinset]
      rw [f]
      change (_ ∧ x≠y ∧ ¬G.Adj x y) ∧ y∈N ↔ _
      exact ⟨fun p => ⟨p.2,(p.1.1.resolve_right (fun q => Finset.disjoint_left.mp st xs q.1)).2⟩,
        fun p => ⟨⟨Or.inl ⟨xs,p.2⟩,fun h => Finset.disjoint_left.mp st xs (h ▸ p.2),free y p.1⟩,p.1⟩⟩
    exact ⟨fun xm => congrArg card (eq A B sep (mem_inter.mp xm).2 rfl),
      fun xm => congrArg card (eq B A sep.symm (mem_inter.mp xm).2 (SquareTwins.cross_swap G A B))⟩
  have split (x) : (mask F N x).card+(mask F X x).card=(mask F W x).card := by
    rw [←mask_add F x N X nx,allW]
  have coreVol : (∑ n∈N,(mask F N n).card)=2*(L.card*T.card) := by
    rw [←cover,sum_union lt,cover,sum_congr rfl (fun x hx => (core x (mem_inter.mp hx).1).1 hx),
      sum_congr rfl (fun x hx => (core x (mem_inter.mp hx).1).2 hx),sum_const,sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
    change L.card*T.card+T.card*L.card=2*(L.card*T.card)
    rw [Nat.mul_comm T.card L.card,two_mul]
  let M := ∑ n∈N,(mask F X n).card
  let O := ∑ x∈X,(mask F X x).card
  have total : 2*(L.card*T.card)+2*M+O=44 := by
    have h := sum_congr (s₁:=W) rfl fun x xm => price x xm
    rw [sum_add_distrib,Wvol,budget,←allW,sum_union nx] at h
    have p := sum_congr (s₁:=N) rfl fun n _ => split n
    have q := sum_congr (s₁:=X) rfl fun x _ => split x
    rw [sum_add_distrib,internal_sum F X N] at q
    rw [sum_add_distrib,coreVol] at p
    rw [allW] at h; dsimp only [M,O]; omega
  have localBill (n) (nn : n∈N) : (mask F N n).card+(mask F X n).card=k n+d n := (split n).trans (price n (nW nn))
  have charged : 2*(L.card*T.card)+M≤32+∑ n∈N,d n := by
    have h := sum_congr (s₁:=N) rfl fun n nn => localBill n nn
    rw [sum_add_distrib,sum_add_distrib,coreVol] at h
    have le := sum_le_sum (s:=N) (f:=k) (g:=fun _ => 4) (fun n _ => width n)
    rw [sum_const,ns,Nat.nsmul_eq_mul] at le
    dsimp only [M]; omega
  constructor
  · intro wide
    change L.card=5 ∨ L.card=6 at wide
    have orientation : (L.card=5 ∧ T.card=3) ∨ (L.card=6 ∧ T.card=2) := by omega
    have jw : J.card=8 := js.trans (full w wr)
    have tw : T⊆W := inter_subset_left.trans nW
    have inc (q) (qm : q∈T) := opp z B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) q qm
    have low (q) (qm : q∈T) : L.card-4≤d q := by
      have h := card_le_card (inc q qm)
      change L.card≤_ at h; rw [price q (tw qm)] at h; have := width q; omega
    let cost := ∑ q∈T,d q
    have need : T.card*(L.card-4)≤cost := by
      have h := sum_le_sum low; rwa [sum_const,Nat.nsmul_eq_mul] at h
    have lim : cost≤4 := budget ▸ sum_le_sum_of_subset (f:=d) tw
    have vertex (x) (xw : x∈W) (xt : x∉T) : d x+cost≤4 := by
      have h := sum_le_sum_of_subset (f:=d) (insert_subset xw tw)
      rwa [sum_insert xt,budget] at h
    have outside (S : Finset V) (sw : S⊆W) (st : Disjoint S T) : (∑ x∈S,d x)+cost≤4 := by
      have h := sum_le_sum_of_subset (f:=d) (union_subset sw tw)
      rwa [sum_union st,budget] at h
    have tight : ∃ q∈T,d q=L.card-4 := by
      by_contra! h
      have le := sum_le_sum (s:=T) (f:=fun _ => L.card-4+1) (g:=d) (fun x xm => by have := low x xm; have := h x xm; omega)
      rw [sum_const,Nat.nsmul_eq_mul] at le
      change _≤cost at le
      rcases orientation with ⟨l,t⟩|⟨l,t⟩ <;> rw [l,t] at le <;> omega
    obtain ⟨q,qm,dq⟩ := tight
    have eq : L=mask F W q := eq_of_subset_of_card_le (inc q qm) (by
      rw [price q (tw qm),dq]; have := width q; omega)
    have qj : q∈J := by
      by_contra ne
      have h := congrArg card eq
      rw [price q (tw qm),dq] at h
      have := miss w q (mem_insert_of_mem (mem_singleton_self _)) ne
      omega
    have ja : J∩A⊆L := eq.symm ▸ opp w B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) q
      (mem_inter.mpr ⟨qj,(mem_inter.mp qm).2⟩)
    have eB : E⊆B := by
      intro x xm
      rcases mem_union.mp (wW (mem_sdiff.mp xm).1) with a|b
      · exact ((mem_sdiff.mp xm).2 (mem_inter.mp (ja (mem_inter.mpr ⟨(mem_sdiff.mp xm).1,a⟩))).1).elim
      · exact b
    have jtot := Jsplit A B sep rfl
    have pw (x) (xm : x∈J∩A) : (J∩B).card≤k x+d x :=
      (card_le_card (opp w A B sep subset_union_right rfl x xm)).trans_eq (price x (wW (mem_inter.mp xm).1))
    have pe (x) (xm : x∈E) : (J∩A).card≤k x+d x :=
      (card_le_card (opp w B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) x
        (mem_inter.mpr ⟨(mem_sdiff.mp xm).1,eB xm⟩))).trans_eq (price x (wW (mem_sdiff.mp xm).1))
    have dis : Disjoint (J∩A) T := sep.mono inter_subset_right inter_subset_right
    have jsw : J∩A⊆W := inter_subset_left.trans wW
    have paid := outside _ jsw dis
    have jb4 : (J∩B).card≤4 := by
      obtain ⟨x,xm⟩ := card_pos.mp (HubStar.touches G sat uv wr)
      have dx := vertex x (jsw xm) (Finset.disjoint_left.mp dis xm)
      have h := pw x xm; have := width x
      by_contra! large
      have le := sum_le_sum (s:=J∩A) (f:=fun _ => 1) (g:=d) (fun n nm => by have := pw n nm; have := width n; omega)
      rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at le
      rcases orientation with ⟨l,t⟩|⟨l,t⟩ <;> rw [l,t] at need <;> omega
    have fee (x) (xe : x∈E) : 1≤d x := by
      have h := pe x xe; have := outer_width x (exW xe); omega
    have et : Disjoint E T := Finset.disjoint_left.mpr (fun x xe xt => (mem_sdiff.mp xe).2 (mem_inter.mp xt).1)
    have epaid := outside E (exW.trans sdiff_subset) et
    have le := sum_le_sum fee
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at le
    have ec : E.card≤1 := by rcases orientation with ⟨l,t⟩|⟨l,t⟩ <;> rw [l,t] at need <;> omega
    have big : L.card=6 := by
      by_contra neq
      obtain ⟨l,t⟩ : L.card=5 ∧ T.card=3 := by omega
      rw [l,t] at need
      rw [l,t] at total charged
      have pay : (∑ n∈N,d n)≤4 := budget ▸ sum_le_sum_of_subset (f:=d) nW
      have positive : 0<O := by omega
      have first : ∃ a∈X,(mask F X a).Nonempty := by
        by_contra! h
        have e := sum_congr (s₁:=X) rfl fun a ax => congrArg card (h a ax)
        simp only [card_empty,sum_const_zero] at e; dsimp only [O] at positive; omega
      -- A neighbour on one side forbids the entire opposite neighbourhood.
      obtain ⟨a,ax,b,bm⟩ := first
      have bx := (mem_inter.mp bm).2
      have ab := (F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
      have offJ (x) (xx : x∈X) (y) (yx : y∈X) (xy : F.Adj x y) : x∉J := by
        intro xj
        have xe : x∈E := mem_sdiff.mpr ⟨xj,(mem_sdiff.mp xx).2⟩
        have dx := vertex x (wW xj) (Finset.disjoint_left.mp et xe)
        have h := outer_width x xx
        have sub := opp w B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) x (mem_inter.mpr ⟨xj,eB xe⟩)
        have ym : y∉J∩A := fun m => (mem_sdiff.mp yx).2 (mem_inter.mp (ja m)).1
        have yf : y∈mask F W x := mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp yx).1⟩
        have bound' := card_le_card (insert_subset yf sub)
        rw [card_insert_of_notMem ym,price x (wW xj)] at bound'
        change (J∩A).card+1≤_ at bound'
        omega
      have aj := offJ a ax b bx ab
      have bj := offJ b bx a ax ab.symm
      have ka := outer_narrow a ax aj
      have kb := outer_narrow b bx bj
      have sub : ({a,b}:Finset V)⊆X := insert_subset ax (singleton_subset_iff.mpr bx)
      have dis' : Disjoint ({a,b}:Finset V) T := nx.symm.mono sub inter_subset_left
      have defic := outside _ (sub.trans sdiff_subset) dis'
      rw [sum_pair ab.ne] at defic
      obtain ⟨sides,ne,no⟩ := ab
      obtain ⟨r,ar,br⟩ := SixCycleCut.nonedge_common G sat ne no
      have rr : r∈R := by
        apply mem_compl.mpr
        intro rw
        have err (v x : V) (vx : x∈G.neighborFinset v) (vr : r∈G.neighborFinset v) (xr : G.Adj x r) :=
          neighbor_independent G sat.prop v x r vx vr xr
        rcases mem_union.mp rw with ra|rb <;> rcases sides with h|h
        · exact err u a h.1 ra ar
        · exact err u b h.2 ra br
        · exact err v b h.2 rb br
        · exact err v a h.1 rb ar
      have rc : r∈C := by
        refine mem_sdiff.mpr ⟨rr,?_⟩
        intro ri
        have an := (G.mem_neighborFinset _ _).mpr ar.symm
        rcases mem_insert.mp ri with e|e
        · exact (mem_sdiff.mp ax).2 (show a∈G.neighborFinset z from e ▸ an)
        · exact aj (show a∈G.neighborFinset w from mem_singleton.mp e ▸ an)
      have sz := row r
      rw [regular r rc,show d r=0 by simp [d,full r rr],show W=A∪B from rfl,mask_add G r A B sep] at sz
      have pa := price a (mem_sdiff.mp ax).1
      have pb := price b (mem_sdiff.mp bx).1
      have ar' := (G.mem_neighborFinset _ _).mpr ar.symm
      have br' := (G.mem_neighborFinset _ _).mpr br.symm
      rcases sides with h|h
      · have ha := card_le_card (opp r A B sep subset_union_right rfl a (mem_inter.mpr ⟨ar',h.1⟩))
        have hb := card_le_card (opp r B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) b (mem_inter.mpr ⟨br',h.2⟩))
        change (mask G B r).card≤_ at ha; change (mask G A r).card≤_ at hb; omega
      · have hb := card_le_card (opp r A B sep subset_union_right rfl b (mem_inter.mpr ⟨br',h.2⟩))
        have ha := card_le_card (opp r B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) a (mem_inter.mpr ⟨ar',h.1⟩))
        change (mask G B r).card≤_ at hb; change (mask G A r).card≤_ at ha; omega
    have sm : T.card=2 := by omega
    rw [big,sm] at need
    have twins : N=J := by
      apply Eq.symm
      apply neighborhood_antichain G sat
      intro x xj
      by_contra xn
      have pos := fee x (mem_sdiff.mpr ⟨xj,xn⟩)
      have dx := vertex x (wW xj) (fun xt => xn (mem_inter.mp xt).1)
      omega
    refine ⟨big,twins,?_⟩
    obtain ⟨o,om⟩ := card_pos.mp (show 0<C.card by omega)
    let P := mask G R o
    let Q := C\P
    have pc : P.card=2 := regular o om
    have inC (x) (xm : x∈R) : mask G R x⊆C := fun y ym =>
      mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yi => Finset.disjoint_left.mp (ki x xm) yi ym⟩
    have pcsub : P⊆C := inC o (cr om)
    have qcsub : Q⊆C := sdiff_subset
    have qc : Q.card=2 := by rw [show Q=C\P from rfl,card_sdiff_of_subset pcsub,cs,pc]
    have pq : Disjoint P Q := disjoint_sdiff
    have allC : P∪Q=C := union_sdiff_of_subset pcsub
    have ip : Independent G P := fun x xm y ym => neighbor_independent G sat.prop o x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
    have cross (x) (xp : x∈P) (y) (yq : y∈Q) : G.Adj x y := by
      have sub : mask G R x⊆Q := fun t tm => mem_sdiff.mpr ⟨inC x (cr (pcsub xp)) tm,fun tp =>
        ip x xp t tp ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)⟩
      have eq := eq_of_subset_of_card_le sub (by change Q.card≤k x; rw [qc,regular x (pcsub xp)])
      exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ yq : y∈mask G R x)).1
    obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
    have iq : Independent G Q := fun x xm y ym => neighbor_independent G sat.prop p x y
      ((G.mem_neighborFinset _ _).mpr (cross p pm x xm)) ((G.mem_neighborFinset _ _).mpr (cross p pm y ym))
    let c (x : V) := decide (x∈A)
    let g (x : V) := decide (x∈P)
    have color (x) (xc : x∈C) (y) (yc : y∈C) (xy : G.Adj x y) : g x≠g y := by
      rcases mem_union.mp (allC.symm ▸ xc : x∈P∪Q) with xp|xq <;> rcases mem_union.mp (allC.symm ▸ yc : y∈P∪Q) with yp|yq
      · exact (ip x xp y yp xy).elim
      · simp [g,xp,show y∉P from fun m => Finset.disjoint_left.mp pq m yq]
      · simp [g,yp,show x∉P from fun m => Finset.disjoint_left.mp pq m xq]
      · exact (iq x xq y yq xy).elim
    have nfree (r) : Independent G (G.neighborFinset r) := fun x xm y ym => neighbor_independent G sat.prop r x y xm ym
    have wok := NineCover.proper G A B (nfree u) (nfree v)
    have zeroW : lossOn G W c=0 := sum_eq_zero fun i im => sum_eq_zero fun j jm =>
      if_neg (fun h => wok i im j jm h.1 h.2)
    have zeroI : lossOn G I c=0 := sum_eq_zero fun i im => sum_eq_zero fun j jm => if_neg (fun h => off i im j (ir jm) h.1)
    have costI (i) (im : i∈I) : (∑ y∈W,mono G c i y)=2 := by
      have ia : i∉A := fun m => (mem_compl.mp (ir im)) (mem_union_left B m)
      have ineq : G.neighborFinset i=N := by
        rcases mem_insert.mp im with e|e
        · rw [e]
        · rw [mem_singleton.mp e]; exact twins.symm
      unfold mono
      rw [sum_boole]
      have eq : W.filter (fun y => G.Adj i y ∧ c i=c y)=G.neighborFinset i∩B := by
        ext y
        by_cases ya : y∈A
        · simp [c,ia,ya,show y∉B from Finset.disjoint_left.mp sep ya]
        · simp [c,ia,ya,W,and_comm]
      rw [eq,ineq]; exact sm
    have wi : Disjoint W I := disjoint_compl_right.mono_right ir
    have cut := loss_on_union G W I wi c
    rw [zeroW,zeroI,sum_congr rfl costI,sum_const,isc,Nat.nsmul_eq_mul] at cut
    have wc : Disjoint (W∪I) C := disjoint_union_left.mpr ⟨disjoint_compl_right.mono_right cr,ci.symm⟩
    have coverall : (W∪I)∪C=univ := by rw [union_assoc,union_comm I C,parts,whole]
    have corners (x) (xm : x∈C) : (mask G (W∪I) x).card=6 := by
      have h := row x
      rw [regular x xm,show d x=0 by simp [d,full x (cr xm)]] at h
      have eq : mask G I x=∅ := eq_empty_iff_forall_notMem.mpr fun i im => off i (mem_inter.mp im).2 x (cr xm)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm
      rw [mask_add G x W I wi,eq,card_empty,add_zero]; omega
    obtain ⟨f,h⟩ := TenFlip.flip_block G (W∪I) C wc c g color
    rw [coverall,cut,sum_congr rfl corners,sum_const,cs,Nat.nsmul_eq_mul] at h
    exact ⟨f,h⟩
  · rintro ⟨l,ja⟩
    change L.card=4 at l
    change (J∩A).card=4 at ja
    have t : T.card=4 := by omega
    have jb : (J∩B).card=4 := by
      have e := Jsplit A B sep rfl
      have h := js.trans (full w wr)
      omega
    -- An exclusive neighbour and the four opposite neighbours of its isolate
    -- would each spend one of the four available degree deficits.
    have twins : N=J := by
      symm
      apply neighborhood_antichain G sat
      intro x xj
      by_contra xn
      have xx : x∈X := mem_sdiff.mpr ⟨wW xj,xn⟩
      have conflict (S T : Finset V) (st : Disjoint S T) (sw : S⊆W) (tw : T⊆W)
          (f : F=SquareTwins.crossG G S T) (xs : x∈S)
          (js : (J∩S).card=4) (jt : (J∩T).card=4) (ns : (N∩S).card=4) : False := by
        have rev := f.trans (SquareTwins.cross_swap G S T)
        have sx := mem_inter.mpr ⟨xj,xs⟩
        have dx : 1≤d x := by
          have h := card_le_card (opp w S T st tw f x sx)
          rw [jt,price x (wW xj)] at h
          have := outer_width x xx
          omega
        have fee (q) (qm : q∈J∩T) : 1≤d q := by
          have qw := wW (mem_inter.mp qm).1
          have all := opp w T S st.symm sw rev q qm
          by_cases qn : q∈N
          · have inc := opp z T S st.symm sw rev q (mem_inter.mpr ⟨qn,(mem_inter.mp qm).2⟩)
            have nx : x∉N∩S := fun m => xn (mem_inter.mp m).1
            have le := card_le_card (insert_subset (all sx) inc)
            rw [card_insert_of_notMem nx,ns,price q qw] at le
            have := width q
            omega
          · have le := card_le_card all
            rw [js,price q qw] at le
            have := outer_width q (mem_sdiff.mpr ⟨qw,qn⟩)
            omega
        have low := sum_le_sum fee
        rw [sum_const,jt,Nat.nsmul_eq_mul] at low
        have high := sum_le_sum_of_subset (f:=d) (insert_subset (wW xj) (show J∩T⊆W from inter_subset_left.trans wW))
        rw [sum_insert (show x∉J∩T from fun m => Finset.disjoint_left.mp st xs (mem_inter.mp m).2),budget] at high
        omega
      rcases mem_union.mp (wW xj) with xa|xb
      · exact conflict A B sep subset_union_left subset_union_right rfl xa ja jb l
      · exact conflict B A sep.symm subset_union_right subset_union_left (SquareTwins.cross_swap G A B) xb jb ja t
    rw [l,t] at total charged
    have pay : (∑ n∈N,d n)≤4 := budget ▸ sum_le_sum_of_subset (f:=d) nW
    have positive : 0<O := by omega
    have first : ∃ a∈X,(mask F X a).Nonempty := by
      by_contra! h
      have e := sum_congr (s₁:=X) rfl fun a ax => congrArg card (h a ax)
      simp only [card_empty,sum_const_zero] at e; dsimp only [O] at positive; omega
    have common (a) (ax : a∈X) (b) (bx : b∈X) (edge : F.Adj a b) :
        ∃ r∈C,G.Adj a r ∧ G.Adj b r := by
      obtain ⟨sides,ne,no⟩ := edge
      obtain ⟨r,ar,br⟩ := SixCycleCut.nonedge_common G sat ne no
      have rr : r∈R := by
        apply mem_compl.mpr
        intro rw
        have err (v x : V) (vx : x∈G.neighborFinset v) (vr : r∈G.neighborFinset v) (xr : G.Adj x r) :=
          neighbor_independent G sat.prop v x r vx vr xr
        rcases mem_union.mp rw with ra|rb <;> rcases sides with h|h
        · exact err u a h.1 ra ar
        · exact err u b h.2 ra br
        · exact err v b h.2 rb br
        · exact err v a h.1 rb ar
      have rc : r∈C := by
        refine mem_sdiff.mpr ⟨rr,?_⟩
        intro ri
        have an := (G.mem_neighborFinset _ _).mpr ar.symm
        rcases mem_insert.mp ri with h|h
        · exact (mem_sdiff.mp ax).2 (show a∈G.neighborFinset z from h ▸ an)
        · exact (mem_sdiff.mp ax).2 (twins ▸ (show a∈G.neighborFinset w from mem_singleton.mp h ▸ an))
      exact ⟨r,rc,ar,br⟩
    have narrow (x) (xm : x∈X) := outer_narrow x xm (twins ▸ (mem_sdiff.mp xm).2)
    have bill (a) (ax : a∈X) (b) (bx : b∈X) (edge : F.Adj a b) : 2≤d a+d b := by
      obtain ⟨r,rc,ar,br⟩ := common a ax b bx edge
      have size := row r
      rw [regular r rc,show d r=0 by simp [d,full r (cr rc)],show W=A∪B from rfl,mask_add G r A B sep] at size
      have pa := price a (mem_sdiff.mp ax).1
      have pb := price b (mem_sdiff.mp bx).1
      have ka := narrow a ax
      have kb := narrow b bx
      have ar' := (G.mem_neighborFinset _ _).mpr ar.symm
      have br' := (G.mem_neighborFinset _ _).mpr br.symm
      rcases edge.1 with h|h
      · have ha := card_le_card (opp r A B sep subset_union_right rfl a (mem_inter.mpr ⟨ar',h.1⟩))
        have hb := card_le_card (opp r B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) b (mem_inter.mpr ⟨br',h.2⟩))
        change (mask G B r).card≤_ at ha; change (mask G A r).card≤_ at hb; omega
      · have hb := card_le_card (opp r A B sep subset_union_right rfl b (mem_inter.mpr ⟨br',h.2⟩))
        have ha := card_le_card (opp r B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) a (mem_inter.mpr ⟨ar',h.1⟩))
        change (mask G B r).card≤_ at hb; change (mask G A r).card≤_ at ha; omega
    obtain ⟨a,ax,b,bm⟩ := first
    have bx := (mem_inter.mp bm).2
    have ab := (F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
    have both := sum_le_sum_of_subset (f:=d) (insert_subset ax (singleton_subset_iff.mpr bx))
    rw [sum_pair ab.ne] at both
    have sumX := sum_union (f:=d) nx
    rw [allW,budget] at sumX
    have pay2 : (∑ n∈N,d n)≤2 := by have := bill a ax b bx ab; omega
    have costs (n) (nn : n∈N) : (mask F X n).card+4=k n+d n := by
      have e := localBill n nn
      rcases mem_union.mp (cover.symm ▸ nn : n∈L∪T) with lm|h
      · rw [(core n nn).1 lm,t] at e; omega
      · rw [(core n nn).2 h,l] at e; omega
    have vol : 8≤O := by omega
    have lockedge (a) (ax : a∈X) (b) (bx : b∈X) (edge : F.Adj a b) :
        (∑ n∈N,d n)=2 ∧
        (∀ n∈N,∀ x∈mask F X n,x=a ∨ x=b) ∧
        ∃ n∈N,(mask F X n).Nonempty := by
      obtain ⟨r,rc,ar,br⟩ := common a ax b bx edge
      have rr := cr rc
      have sides := edge.1
      obtain ⟨t,tc,meet⟩ := SquareTwins.partner G sat.prop R C six cr regular closed r rc
      have ceil : (mask G N t).card≤6 := by
        have h := row t
        rw [regular t tc] at h
        have le := card_le_card (inter_subset_inter_left (s:=G.neighborFinset t) nW)
        change (mask G N t).card≤(mask G W t).card at le
        omega
      have hit (n) (nn : n∈N) (nr : G.Adj n r) : ∃ y∈mask F X n,y=a ∨ y=b := by
        have item (y) (yx : y∈X) (yr : G.Adj y r) (across : (n∈A ∧ y∈B) ∨ (n∈B ∧ y∈A)) :
            y∈mask F X n := mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr
          ⟨across,fun eq => (mem_sdiff.mp yx).2 (eq ▸ nn),
           neighbor_independent G sat.prop r n y ((G.mem_neighborFinset _ _).mpr nr.symm)
              ((G.mem_neighborFinset _ _).mpr yr.symm)⟩,yx⟩
        rcases mem_union.mp (nW nn) with na|nb <;> rcases sides with s|s
        · exact ⟨b,item b bx br (Or.inl ⟨na,s.2⟩),Or.inr rfl⟩
        · exact ⟨a,item a ax ar (Or.inl ⟨na,s.1⟩),Or.inl rfl⟩
        · exact ⟨a,item a ax ar (Or.inr ⟨nb,s.1⟩),Or.inl rfl⟩
        · exact ⟨b,item b bx br (Or.inr ⟨nb,s.2⟩),Or.inr rfl⟩
      obtain ⟨paid,lock⟩ := SquareTwins.locked G F N X k d ns pay2 a b r t ceil costs (fun n _ => width n) (fun n _ => meet n) hit
      refine ⟨paid,lock,?_⟩
      have rz : z≠r := fun eq => (mem_sdiff.mp rc).2 (eq ▸ mem_insert_self _ _)
      have nor : ¬G.Adj z r := off z (mem_insert_self _ _) r rr
      obtain ⟨n,zn,rn⟩ := SixCycleCut.nonedge_common G sat rz nor
      have nn := (G.mem_neighborFinset _ _).mpr zn
      obtain ⟨j,jm,_⟩ := hit n nn rn.symm
      exact ⟨n,nn,j,jm⟩
    obtain ⟨paid,_,n,nn,t,tm⟩ := lockedge a ax b (mem_inter.mp bm).2 ((F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1)
    have tx := (mem_inter.mp tm).2
    have star := SquareTwins.star_volume F X t tx fun i hi j hj ij => (lockedge i hi j hj ij).2.1 n nn t tm
    rw [paid] at sumX
    have dt := single_le_sum (s:=X) (f:=d) (fun _ _ => Nat.zero_le _) tx
    have tk := outer_width t tx
    have charge := split t
    rw [price t (mem_sdiff.mp tx).1] at charge
    have npos : 0<(mask F N t).card := card_pos.mpr ⟨n,mem_inter.mpr
      ⟨(F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (mem_inter.mp tm).1).symm,nn⟩⟩
    change O≤2*(mask F X t).card at star
    have := narrow t tx
    omega

private theorem wide (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let R := (A∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∀ i∈R,G.degree i=8) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ((G.neighborFinset z∩A).card=5 ∨ (G.neighborFinset z∩A).card=6) →
    (G.neighborFinset z∩A).card=6 ∧ G.neighborFinset z=G.neighborFinset w ∧
      ∃ c : V → Bool,lossOn G univ c≤32 := by
  intro A R six four full z zr w wr zw iz iw
  exact (splits G sat order mass cap uv six four full z zr w wr zw iz iw).1

/-- A six-to-two split forces equal neighbourhoods and a cut losing at most sixteen edges. -/
theorem six_side_sixteen_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let R := (A∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∀ i∈R,G.degree i=8) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (G.neighborFinset z∩A).card=6 → G.neighborFinset z=G.neighborFinset w ∧
      ∃ c : V → Bool,lossOn G univ c≤32 := by
  intro A R six four full z zr w wr zw iz iw h
  exact (wide G sat order mass cap uv six four full z zr w wr zw iz iw (Or.inr h)).2

#print axioms six_side_sixteen_cut

/-- A five-to-three split cannot occur at full residual degree. -/
theorem excludes_five_side (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let R := (A∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∀ i∈R,G.degree i=8) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (G.neighborFinset z∩A).card≠5 := by
  intro A R six four full z zr w wr zw iz iw h
  have eq := (wide G sat order mass cap uv six four full z zr w wr zw iz iw (Or.inl h)).1
  change (G.neighborFinset z∩A).card=6 at eq
  omega

#print axioms excludes_five_side

/-- Two full-degree residual isolates cannot both have a balanced four-to-four split
when all six residual vertices have full degree. -/
theorem balanced_pair_impossible (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let R := (A∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∀ i∈R,G.degree i=8) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ¬((G.neighborFinset z∩A).card=4 ∧ (G.neighborFinset w∩A).card=4) := by
  intro A R six four full z zr w wr zw iz iw
  exact (splits G sat order mass cap uv six four full z zr w wr zw iz iw).2

#print axioms balanced_pair_impossible

/-- In any counterexample each residual isolate divides its eight neighbours equally
between the two root neighbourhoods, whenever the residual contains another isolate. -/
private theorem two_isolates_balanced (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (G.neighborFinset z∩A).card=4 ∧ (G.neighborFinset z∩B).card=4 := by
  classical
  intro A B R six four bad z zr w wr zw iz iw
  have full := SquareOne.two_isolates_residual_full G sat order mass cap uv six four bad z zr w wr zw iz iw
  change ∀ i∈R,G.degree i=8 at full
  have zz := full z zr
  have zero : (∑ x∈R,(8-G.degree x))=0 := sum_eq_zero fun x xm => by rw [full x xm,Nat.sub_self]
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have h := fun k => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six z zr
    ⟨g,fun x xm y ym e => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 e⟩ k)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+(8-G.degree z)+
    2*max (G.neighborFinset z∩A).card (G.neighborFinset z∩B).card at h
  rw [four,zero,zz] at h
  have exclude (cut : ∃ c : V → Bool,lossOn G univ c≤32) : False := by
    obtain ⟨c,hc⟩ := cut
    exact bad ⟨c,by omega⟩
  have smallA (big : 5≤(G.neighborFinset z∩A).card) : False := by
    have split : (G.neighborFinset z∩A).card=5 ∨ (G.neighborFinset z∩A).card=6 := by omega
    exact exclude (wide G sat order mass cap uv six four full z zr w wr zw iz iw split).2.2
  have smallB (big : 5≤(G.neighborFinset z∩B).card) : False := by
    have split : (G.neighborFinset z∩B).card=5 ∨ (G.neighborFinset z∩B).card=6 := by omega
    have rev := wide G sat order mass cap uv.symm
    dsimp only at rev
    rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at rev
    exact exclude (rev six four full z zr w wr zw iz iw split).2.2
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have ab := mask_add G z A B sep
  have rest := mask_add G z (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
  rw [show (A∪B)∪R=univ from union_compl _,show mask G R z=∅ from iz,card_empty,add_zero,ab] at rest
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,zz] at rest
  change 8=(G.neighborFinset z∩A).card+(G.neighborFinset z∩B).card at rest
  have ha : ¬5≤(G.neighborFinset z∩A).card := smallA
  have hb : ¬5≤(G.neighborFinset z∩B).card := smallB
  omega



/-- If two of the six common nonneighbours are isolated in a four-edge residual,
at most seventeen edge deletions make the original graph bipartite. -/
theorem two_isolates_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four z zr w wr zw iz iw
  by_contra bad
  have full := SquareOne.two_isolates_residual_full G sat order mass cap uv six four bad z zr w wr zw iz iw
  have a := two_isolates_balanced G sat order mass cap uv six four bad z zr w wr zw iz iw
  have b := two_isolates_balanced G sat order mass cap uv six four bad w wr z zr zw.symm iw iz
  exact (splits G sat order mass cap uv six four full z zr w wr zw iz iw).2 ⟨a.1,b.1⟩

#print axioms two_isolates_cut
/-- With six common nonneighbours, a counterexample spanning more than three
residual edges has exactly four, exactly one isolate, and residual maximum degree at most three. -/
theorem four_edges_unique_isolate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.induce (R:Set V)).edgeFinset.card≤3 ∨
      ((G.induce (R:Set V)).edgeFinset.card=4 ∧
        (∃! w, w∈R ∧ G.neighborFinset w∩R=∅) ∧ ∀ z∈R,(G.neighborFinset z∩R).card≤3) := by
  classical
  intro R six bad
  rcases FourLeaf.sparse_or_isolated_subcubic G sat order mass cap uv six bad with sparse|⟨four,⟨z,zr,iz⟩,capR⟩
  · exact Or.inl sparse
  · refine Or.inr ⟨four,⟨z,⟨zr,iz⟩,?_⟩,capR⟩
    intro w hw
    by_contra ne
    exact bad (two_isolates_cut G sat order mass cap uv six four w hw.1 z zr ne hw.2 iz)

#print axioms four_edges_unique_isolate
end Erdos23AdjacentNine.SquareWide
