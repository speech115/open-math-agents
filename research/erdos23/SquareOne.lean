import SquareTwins

/-! Two isolated vertices in a four-edge residual at deficit one. Compare the
root-side attachments of the two isolates, then charge missing cross pairs
to the three units of degree deficit outside the residual. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareOne
open private mask mask_add mask_disjoint internal_sum neighbor_independent Independent
  FiveHighParts.induced_volume from AdjacentNine
open private SquareThree.alpha SquareThree.add_isolates from SquareThree
open private neighborhood_antichain from BicliqueIsolates
open private SquareTwo.confined from SquareTwo
open private HubStar.touches HubStar.root_sizes from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private SquareTwins.crossG SquareTwins.row_price SquareTwins.cross_swap SquareTwins.partner
  SquareTwins.star_volume SquareTwins.locked from SquareTwins
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Choose an unbalanced full isolate first, if one exists.
private theorem oriented (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=1 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    G.degree z=8 → ((G.neighborFinset z∩G.neighborFinset u).card=4 → G.degree w=8 →
      (G.neighborFinset w∩G.neighborFinset u).card=4) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four one z zr w wr zw iz iw dz choice
  by_contra bad
  let A := G.neighborFinset u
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
  let D := N\J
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
  have small := SquareThree.alpha G sat order mass cap uv bad six four
  have ind (x) : Independent G (mask G R x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have width (x) : k x≤4 := small _ inter_subset_right (ind x)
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
  have volW : ∑ x∈W,k x=39 := by
    have e := sum_congr (s₁:=R) rfl fun r _ => row r
    rw [sum_add_distrib,sum_add_distrib,volR,show (∑ r∈R,d r)=1 from one,
      sum_const,six,Nat.nsmul_eq_mul,internal_sum G R W] at e
    change _+8+1=6*8 at e; dsimp only [k]; omega
  have budget : ∑ x∈W,d x=3 := by
    have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
    have e := sum_union (f:=d) (show Disjoint W R from disjoint_compl_right)
    rw [whole,show (∑ r∈R,d r)=1 from one] at e
    dsimp only [d] at e ⊢; omega
  have pay : (∑ n∈N,d n)≤3 := budget ▸ sum_le_sum_of_subset (f:=d) nW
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
  have sideCap : 2*max L.card T.card≤11 := by
    obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
    have h := fun k => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six z zr
      ⟨g,fun x xm y ym e => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 e⟩ k)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+(8-G.degree z)+2*max L.card T.card at h
    rw [four,one,dz] at h; omega
  have casesLT : (L.card=3 ∧ T.card=5) ∨ (L.card=4 ∧ T.card=4) ∨ (L.card=5 ∧ T.card=3) := by
    have := Nat.le_max_left L.card T.card; have := Nat.le_max_right L.card T.card; omega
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
  have total : 2*(L.card*T.card)+2*M+O=42 := by
    have h := sum_congr (s₁:=W) rfl fun x xm => price x xm
    rw [sum_add_distrib,volW,budget,←allW,sum_union nx] at h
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
  have positive : 0<O := by
    rcases casesLT with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩ <;> rw [l,h] at total charged <;> omega
  have first : ∃ a∈X,(mask F X a).Nonempty := by
    by_contra! h
    have e := sum_congr (s₁:=X) rfl fun a ax => congrArg card (h a ax)
    simp only [card_empty,sum_const_zero] at e; dsimp only [O] at positive; omega
  -- A neighbour on one side forbids the entire opposite neighbourhood.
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
  have sx := sum_union (f:=d) nx
  rw [allW,budget] at sx
  -- In a 5+3 split all deficit is spent on the three vertices. They
  -- each see the other isolate and miss exactly the same five vertices.
  have asym (S T : Finset V) (st : Disjoint S T) (hw : S∪T=W) (f : F=SquareTwins.crossG G S T)
      (p5 : (N∩S).card=5) (q3 : (N∩T).card=3) (touch : (J∩S).Nonempty) :
      E.card≤1 ∧ (N=J ∨ G.degree w<8) := by
    let P := N∩S
    let Q := N∩T
    have sw : S⊆W := hw ▸ subset_union_left
    have tw : T⊆W := hw ▸ subset_union_right
    have rev : F=SquareTwins.crossG G T S := f.trans (SquareTwins.cross_swap G S T)
    have qw : Q⊆W := inter_subset_left.trans nW
    have inc (q) (qm : q∈Q) := opp z T S st.symm sw rev q qm
    have low (q) (qm : q∈Q) : 1≤d q := by
      have h := card_le_card (inc q qm); rw [p5,price q (qw qm)] at h; have := width q; omega
    have h := sum_le_sum low
    change (∑ _q∈Q,(1:ℕ))≤∑ q∈Q,d q at h
    rw [sum_const,show Q.card=3 from q3,Nat.nsmul_eq_mul] at h
    have lim : (∑ q∈Q,d q)≤3 := budget ▸ sum_le_sum_of_subset (f:=d) qw
    have exactD (q) (qm : q∈Q) : d q=1 := by
      have pos := low q qm
      by_contra ne
      have e := sum_lt_sum low ⟨q,qm,by omega⟩
      rw [sum_const,show Q.card=3 from q3,Nat.nsmul_eq_mul] at e; omega
    have full (x) (xw : x∈W) (xq : x∉Q) : d x=0 := by
      have e := sum_le_sum_of_subset (f:=d) (insert_subset xw qw)
      rw [sum_insert xq,budget] at e; omega
    have qj : Q⊆J := by
      intro q qm
      by_contra ne
      have le := card_le_card (inc q qm); rw [p5,price q (qw qm),exactD q qm] at le
      have := miss w q (mem_insert_of_mem (mem_singleton_self _)) ne; omega
    obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by change 0<(N∩T).card; omega)
    have eq : P=mask F W q := eq_of_subset_of_card_le (inc q qm) (by
      rw [price q (qw qm),exactD q qm,show P.card=5 from p5]; have := width q; omega)
    have jp : J∩S⊆P := eq.symm ▸ opp w T S st.symm sw rev q (mem_inter.mpr ⟨qj qm,(mem_inter.mp qm).2⟩)
    have eSub : E⊆(J∩T)\Q := by
      intro y ym
      have yj := (mem_sdiff.mp ym).1; have yn := (mem_sdiff.mp ym).2
      rcases mem_union.mp (hw.symm ▸ wW yj : y∈S∪T) with ys|yt
      · exact (yn (mem_inter.mp (jp (mem_inter.mpr ⟨yj,ys⟩))).1).elim
      · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨yj,yt⟩,fun m => yn (mem_inter.mp m).1⟩
    obtain ⟨i,im⟩ := touch
    have iS := (mem_inter.mp im).2
    have di := full i (sw iS) (fun qm => Finset.disjoint_left.mp st iS (mem_inter.mp qm).2)
    have jcap := card_le_card (opp w S T st tw f i im)
    rw [price i (sw iS),di,add_zero] at jcap
    have wi := width i
    have eh := card_le_card eSub
    have qsub : Q⊆J∩T := fun x xm => mem_inter.mpr ⟨qj xm,(mem_inter.mp xm).2⟩
    rw [card_sdiff_of_subset qsub,show Q.card=3 from q3] at eh
    change (J∩T).card≤k i at jcap
    refine ⟨by omega,?_⟩
    by_cases eq' : N=J
    · exact Or.inl eq'
    · right
      have ne : ¬J⊆N := fun sub => eq' (neighborhood_antichain G sat sub).symm
      obtain ⟨y,yj,yn⟩ := not_subset.mp ne
      have ye : y∈E := mem_sdiff.mpr ⟨yj,yn⟩
      have ym := mem_sdiff.mp (eSub ye)
      have out := outer_width y (exW ye)
      have dy := full y (wW yj) ym.2
      have le := card_le_card (opp w T S st.symm sw rev y ym.1)
      rw [price y (wW yj),dy,add_zero] at le
      change (J∩S).card≤k y at le
      have sum := Jsplit S T st hw
      omega
  have balanced (l : L.card=4) (t : T.card=4) :
      E.card≤1 ∧ ((N=J ∨ G.degree w<8) ∨ 1≤∑ x∈X,d x) := by
    have base (n) (nn : n∈N) : (mask F N n).card=4 := by
      rcases mem_union.mp (cover.symm ▸ nn : n∈L∪T) with m|m
      · exact ((core n nn).1 m).trans t
      · exact ((core n nn).2 m).trans l
    have strict : 0<M := by
      by_contra! zero
      have tight (n) (nn : n∈N) : (mask F W n).card=4 := by
        have le := single_le_sum (s:=N) (f:=fun i => (mask F X i).card) (fun _ _ => Nat.zero_le _) nn
        change _≤M at le
        have h := split n; rw [base n nn] at h; omega
      have near (n) (nm : n∈L) : B\G.neighborFinset n=mask G B z := by
        have sub := opp z A B sep subset_union_right rfl n nm
        have eq := eq_of_subset_of_card_le sub (by rw [tight n (mem_inter.mp nm).1]; exact t.ge)
        rw [show mask F W n=_ from SquareTwins.row_price G sep (mem_inter.mp nm).2] at eq
        exact eq.symm
      have far (n) (nm : n∈T) : A\G.neighborFinset n=mask G A z := by
        have sub := opp z B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) n nm
        have eq := eq_of_subset_of_card_le sub (by rw [tight n (mem_inter.mp nm).1]; exact l.ge)
        rw [show F=SquareTwins.crossG G B A from SquareTwins.cross_swap G A B,
          show W=B∪A from union_comm _ _,SquareTwins.row_price G sep.symm (mem_inter.mp nm).2] at eq
        exact eq.symm
      have inside := SquareTwo.confined G sat uv iz near far
      have le := sum_le_sum (s:=R) (f:=fun r => (mask G W r).card) (g:=fun r => (mask G N r).card) (by
        intro r rm; exact card_le_card (fun _ tm => mem_inter.mpr ⟨(mem_inter.mp tm).1,inside r rm tm⟩))
      rw [internal_sum G R W,internal_sum G R N] at le
      change (∑ x∈W,k x)≤∑ x∈N,k x at le
      have h := sum_le_sum (s:=N) (f:=k) (g:=fun _ => 4) (fun n _ => width n)
      rw [sum_const,ns,Nat.nsmul_eq_mul] at h; omega
    let flag (n : V) : ℕ := if n∈J then 0 else 1
    have paid := sum_le_sum (s:=N) (f:=fun n => (mask F X n).card+flag n) (g:=d) (by
      intro n nn
      have h := localBill n nn; rw [base n nn] at h; have := width n
      by_cases nj : n∈J
      · simp only [flag,if_pos nj,add_zero]; omega
      · have := miss w n (mem_insert_of_mem (mem_singleton_self _)) nj
        simp only [flag,if_neg nj]; omega)
    have cnt : (∑ n∈N,flag n)=D.card := by
      rw [show D=N.filter (fun n => n∉J) by ext; simp [D]]
      exact (sum_congr rfl fun n _ => (show flag n=(if n∉J then (1:ℕ) else 0) by unfold flag; split <;> rfl)).trans
        (Finset.sum_boole (R:=ℕ) _ _)
    rw [sum_add_distrib,cnt] at paid
    change M+D.card≤_ at paid
    have dif := card_sdiff_add_card_inter N J
    have dif' := card_sdiff_add_card_inter J N
    rw [inter_comm J N] at dif'
    change D.card+_=N.card at dif
    change E.card+_=J.card at dif'
    by_cases dw : G.degree w=8
    · have bar : (J∩A).card=4 := choice l dw
      have bs := Jsplit A B sep rfl
      have bar' : (J∩B).card=4 := by omega
      have fee (x) (xe : x∈E) : 1≤d x := by
        have xx := exW xe; have yy := (mem_sdiff.mp xe).1
        have pw := price x (wW yy); have k3 := outer_width x xx
        rcases mem_union.mp (wW yy) with xa|xb
        · have le := card_le_card (opp w A B sep subset_union_right rfl x (mem_inter.mpr ⟨yy,xa⟩))
          change (J∩B).card≤_ at le; omega
        · have le := card_le_card (opp w B A sep.symm subset_union_left (SquareTwins.cross_swap G A B) x (mem_inter.mpr ⟨yy,xb⟩))
          change (J∩A).card≤_ at le; omega
      have le := (sum_le_sum fee).trans (sum_le_sum_of_subset (f:=d) exW)
      rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at le
      refine ⟨by omega,?_⟩
      by_cases eq : N=J
      · exact Or.inl (Or.inl eq)
      · have ne : ¬J⊆N := fun sub => eq (neighborhood_antichain G sat sub).symm
        obtain ⟨i,ij,inn⟩ := not_subset.mp ne
        have pos : 0<E.card := card_pos.mpr ⟨i,mem_sdiff.mpr ⟨ij,inn⟩⟩
        exact Or.inr (by omega)
    · have cw := cap w; exact ⟨by omega,Or.inl (Or.inr (by omega))⟩
  obtain ⟨eone,reason⟩ : E.card≤1 ∧ ((N=J ∨ G.degree w<8) ∨ 1≤∑ x∈X,d x) := by
    rcases casesLT with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
    · have rev : w∈(B∪A)ᶜ := by rwa [union_comm]
      have v := asym B A sep.symm (union_comm _ _) (SquareTwins.cross_swap G A B) h l
        (card_pos.mp (HubStar.touches G sat uv.symm rev))
      exact ⟨v.1,Or.inl v.2⟩
    · exact balanced l h
    · have v := asym A B sep rfl rfl l h (card_pos.mp (HubStar.touches G sat uv wr))
      exact ⟨v.1,Or.inl v.2⟩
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
      · have eq := mem_singleton.mp h
        have ya : a∈E := mem_sdiff.mpr ⟨(show a∈G.neighborFinset w from eq ▸ an),(mem_sdiff.mp ax).2⟩
        have yb : b∈E := mem_sdiff.mpr ⟨(show b∈G.neighborFinset w from eq ▸ (G.mem_neighborFinset _ _).mpr br.symm),(mem_sdiff.mp bx).2⟩
        have h := card_le_card (insert_subset ya (singleton_subset_iff.mpr yb))
        rw [card_pair ne] at h; omega
    exact ⟨r,rc,ar,br⟩
  -- A corner at deficit one has at least five external neighbours.
  -- Each of the two missing endpoints must miss every opposite neighbour of the corner.
  have bill (a) (ax : a∈X) (b) (bx : b∈X) (edge : F.Adj a b) (why : N=J ∨ G.degree w<8) : 1≤d a+d b := by
    obtain ⟨r,rc,ar,br⟩ := common a ax b bx edge
    have size := row r
    rw [regular r rc] at size
    have dr := single_le_sum (s:=R) (f:=d) (fun _ _ => Nat.zero_le _) (cr rc)
    rw [show (∑ x∈R,d x)=1 from one] at dr
    have cross (x) (xr : G.Adj x r) (S T : Finset V) (xs : x∈S) (st : Disjoint S T)
        (f : F=SquareTwins.crossG G S T) (tw : T⊆W) : mask G T r⊆mask F W x := by
      intro j jm
      refine mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr ?_,tw (mem_inter.mp jm).2⟩
      rw [f]
      exact ⟨Or.inl ⟨xs,(mem_inter.mp jm).2⟩,fun e => Finset.disjoint_left.mp st xs (e ▸ (mem_inter.mp jm).2),
        neighbor_independent G sat.prop r x j ((G.mem_neighborFinset _ _).mpr xr.symm) (mem_inter.mp jm).1⟩
    have g := mask_add G r A B sep
    change (mask G W r).card=_ at g
    have pa := price a (mem_sdiff.mp ax).1
    have pb := price b (mem_sdiff.mp bx).1
    have few : k a+k b+d r≤5 := by
      rcases why with eq|low
      · have ca := outer_narrow a ax (eq ▸ (mem_sdiff.mp ax).2)
        have cb := outer_narrow b bx (eq ▸ (mem_sdiff.mp bx).2)
        omega
      · have rw' : r≠w := fun eq => (mem_sdiff.mp rc).2 (eq ▸ mem_insert_of_mem (mem_singleton_self _))
        have bs := sum_le_sum_of_subset (f:=d) (insert_subset (cr rc) (singleton_subset_iff.mpr wr))
        rw [sum_pair rw',show (∑ x∈R,d x)=1 from one] at bs
        have dw : 0<d w := by change 0<8-G.degree w; omega
        have ne : a∉J ∨ b∉J := by
          by_contra! h
          have am : a∈E := mem_sdiff.mpr ⟨h.1,(mem_sdiff.mp ax).2⟩
          have bm : b∈E := mem_sdiff.mpr ⟨h.2,(mem_sdiff.mp bx).2⟩
          have le := card_le_card (insert_subset am (singleton_subset_iff.mpr bm))
          rw [card_pair edge.ne] at le; omega
        rcases ne with h|h
        · have := outer_narrow a ax h; have := outer_width b bx; omega
        · have := outer_narrow b bx h; have := outer_width a ax; omega
    rcases edge.1 with h|h
    · have := card_le_card (cross a ar A B h.1 sep rfl subset_union_right)
      have := card_le_card (cross b br B A h.2 sep.symm (SquareTwins.cross_swap G A B) subset_union_left)
      omega
    · have := card_le_card (cross b br A B h.2 sep rfl subset_union_right)
      have := card_le_card (cross a ar B A h.1 sep.symm (SquareTwins.cross_swap G A B) subset_union_left)
      omega
  obtain ⟨a,ax,b,bm⟩ := first
  have bx := (mem_inter.mp bm).2
  have ab := (F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
  have both := sum_le_sum_of_subset (f:=d) (insert_subset ax (singleton_subset_iff.mpr bx))
  rw [sum_pair ab.ne] at both
  have sumX := sum_union (f:=d) nx
  rw [allW,budget] at sumX
  have pay2 : (∑ n∈N,d n)≤2 := by
    rcases reason with why|le
    · have := bill a ax b bx ab why; omega
    · omega
  have side (S : Finset V) (sn : S⊆N) (size : S.card=3) (big : ∀ n∈S,(mask F N n).card=5) : False := by
    have cost := sum_le_sum (s:=S) (f:=fun _ => 1) (g:=d) (fun n nm => by
      have h := localBill n (sn nm); rw [big n nm] at h; have := width n; omega)
    rw [sum_const,size,Nat.nsmul_eq_mul] at cost
    have le := sum_le_sum_of_subset (f:=d) sn; omega
  have sizes : L.card=4 ∧ T.card=4 := by
    rcases casesLT with ⟨l,h⟩|bal|⟨l,h⟩
    · exact (side L inter_subset_left l (fun n nm => ((core n (mem_inter.mp nm).1).1 nm).trans h)).elim
    · exact bal
    · exact (side T inter_subset_left h (fun n nm => ((core n (mem_inter.mp nm).1).2 nm).trans l)).elim
  have costs (n) (nn : n∈N) : (mask F X n).card+4=k n+d n := by
    have e := localBill n nn
    rcases mem_union.mp (cover.symm ▸ nn : n∈L∪T) with l|h
    · rw [(core n nn).1 l,sizes.2] at e; omega
    · rw [(core n nn).2 h,sizes.1] at e; omega
  have vol : 6≤O := by rw [sizes.1,sizes.2] at total charged; omega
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
  by_cases eq : N=J
  · have narrow := outer_narrow t tx (eq ▸ (mem_sdiff.mp tx).2); omega
  · have ne : ¬N⊆J := fun le => eq (neighborhood_antichain G sat le)
    obtain ⟨i,inn,ij⟩ := not_subset.mp ne
    have short := miss w i (mem_insert_of_mem (mem_singleton_self _)) ij
    have strict := sum_lt_sum (s:=N) (f:=fun n => (mask F X n).card) (g:=d)
      (fun n nm => by have := costs n nm; have := width n; omega)
      ⟨i,inn,by have := costs i inn; omega⟩
    change M<_ at strict
    rw [sizes.1,sizes.2] at total
    omega


/-- Two isolated vertices of a four-edge residual at deficit one
have a cut losing at most seventeen edges. -/
theorem two_isolates_deficit_one_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=1 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four one z zr w wr zw iz iw
  have full : G.degree z=8 ∨ G.degree w=8 := by
    have h := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (insert_subset zr (singleton_subset_iff.mpr wr))
    rw [sum_pair zw,one] at h
    have := cap z; have := cap w; omega
  let bal (i : V) := (G.neighborFinset i∩G.neighborFinset u).card=4
  by_cases hz : G.degree z=8 ∧ ¬bal z
  · exact oriented G sat order mass cap uv six four one z zr w wr zw iz iw hz.1 (fun b => (hz.2 b).elim)
  by_cases hw : G.degree w=8 ∧ ¬bal w
  · exact oriented G sat order mass cap uv six four one w wr z zr zw.symm iw iz hw.1 (fun b => (hw.2 b).elim)
  rcases full with dz|dw
  · exact oriented G sat order mass cap uv six four one z zr w wr zw iz iw dz (fun _ dw => by
      change bal w; by_contra b; exact hw ⟨dw,b⟩)
  · exact oriented G sat order mass cap uv six four one w wr z zr zw.symm iw iz dw (fun _ dz => by
      change bal z; by_contra b; exact hz ⟨dz,b⟩)

#print axioms two_isolates_deficit_one_cut

/-- Any surviving counterexample with this residual has six full-degree vertices there. -/
theorem two_isolates_residual_full (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∀ i∈R,G.degree i=8 := by
  intro R six four bad z zr w wr zw iz iw i im
  have h := SquareTwins.two_isolates_deficit_at_most_one G sat order mass cap uv six four bad z zr w wr zw iz iw
  change (∑ x∈R,(8-G.degree x))≤1 at h
  have ne (eq : (∑ x∈R,(8-G.degree x))=1) := bad
    (two_isolates_deficit_one_cut G sat order mass cap uv six four eq z zr w wr zw iz iw)
  have le := single_le_sum (s:=R) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) im
  rcases h.lt_or_eq with small|eq
  · have := cap i; omega
  · exact (ne eq).elim

#print axioms two_isolates_residual_full
end Erdos23AdjacentNine.SquareOne
