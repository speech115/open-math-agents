import LastStar

/-! In a balanced bipartite twelve-edge residual, a counterexample can
only have the four corners of one rectangle as its missing cross edges. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace SquareHoles

open private PairCharge.possible PairCharge.profile PairCharge.count_missing from PairCharge
open private mask mask_add Independent independent_zero volume_union internal_sum
  neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.count_holes DenseThirteen.holes from Thirteen

-- A missing pair whose first endpoint has one gap and whose other
-- endpoint has one or two leaves too little room for the root-side rows.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ (j : Fin 2) (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 5 (5+j.val) 4 4 (2+j.val) a.val c.val k.val l.val=false := by
  intro j dp dq
  fin_cases j <;> fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private noncomputable abbrev gaps (S : Finset V) (x : V) := S\G.neighborFinset x

private theorem neighbor_size (P Q F : Finset V) (join : P∪Q=F) (sep : Disjoint P Q)
    (ip : Independent G P) {x : V} (xm : x∈P) :
    (mask G F x).card+(gaps G Q x).card=Q.card := by
  classical
  have zero : mask G P x=∅ := eq_empty_iff_forall_notMem.mpr (fun y ym =>
    ip x xm y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have split := mask_add G x P Q sep
  rw [join,zero,card_empty,zero_add] at split
  rw [split,card_sdiff]
  exact Nat.add_sub_of_le (card_le_card inter_subset_right)

private theorem leaf (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (F : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (width : ∀ z,(mask G F z).card≤4)
    (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q)
    (ip : Independent G P) (iq : Independent G Q) (pc : P.card=4) (qc : Q.card=4)
    {p q : V} (pm : p∈P) (qm : q∈gaps G Q p) (one : (gaps G Q p).card=1) :
    3≤(gaps G P q).card := by
  classical
  by_contra! small
  obtain ⟨qQ,notNear⟩ := mem_sdiff.mp qm
  have gap : ¬G.Adj p q := fun e => notNear ((G.mem_neighborFinset _ _).mpr e)
  have pos : 0<(gaps G P q).card := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨pm,
    fun e => gap ((G.mem_neighborFinset _ _).mp e).symm⟩⟩
  let j := (gaps G P q).card-1
  have j2 : j<2 := by dsimp [j]; omega
  have jq : (gaps G P q).card=1+j := by dsimp [j]; omega
  have joint (z : V) (zp : G.Adj z p) (zq : G.Adj z q) : (mask G F z).card≤2+j := by
    have avoid {a i : V} (za : G.Adj z a) (im : i∈mask G F z) : i∉G.neighborFinset a :=
      fun ai => neighbor_independent G sat.prop z a i ((G.mem_neighborFinset _ _).mpr za)
        (mem_inter.mp im).1 ((G.mem_neighborFinset _ _).mp ai)
    have subset : mask G F z⊆gaps G P q∪gaps G Q p := by
      intro i im
      exact (mem_union.mp (cover.symm ▸ (mem_inter.mp im).2)).elim
        (fun iP => mem_union_left _ (mem_sdiff.mpr ⟨iP,avoid zq im⟩))
        (fun iQ => mem_union_right _ (mem_sdiff.mpr ⟨iQ,avoid zp im⟩))
    have bound := (card_le_card subset).trans (card_union_le ..)
    omega
  have pdeg := neighbor_size G P Q F cover dis ip pm
  have qdeg := neighbor_size G Q P F ((union_comm ..).trans cover) dis.symm iq qQ
  obtain ⟨dp,dq,a,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F defF P Q cover dis ip iq pm qQ gap
    4 4 (2+j) (fun z _ => width z) (fun z _ => width z) joint
  have no := table ⟨j,j2⟩ dp dq a c k l
  change PairCharge.possible dp.val dq.val 5 (5+j) 4 4 (2+j) a.val c.val k.val l.val=false at no
  rw [show 8-(mask G F p).card=5 by omega,show 8-(mask G F q).card=5+j by omega,no] at ok
  contradiction

-- With four gaps in total, a three-gap row leaves just one gap
-- elsewhere. Its column can then have at most two gaps.
private theorem no_three (P Q : Finset V) (total : (∑ x∈P,(gaps G Q x).card)=4)
    (cap : ∀ p∈P,(gaps G Q p).card≤3)
    (force : ∀ p∈P,∀ q∈gaps G Q p,(gaps G Q p).card=1 → 3≤(gaps G P q).card) :
    ∀ p∈P,(gaps G Q p).card≤2 := by
  classical
  intro p pm
  by_contra! high
  have lim := cap p pm
  have rest := sum_erase_add P (fun x => (gaps G Q x).card) pm
  have one : (∑ x∈P.erase p,(gaps G Q x).card)=1 := by omega
  obtain ⟨r,rm,hr⟩ : ∃ r∈P.erase p,0<(gaps G Q r).card := by
    by_contra! no
    have z := sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (no i hi))
    omega
  have more := sum_erase_add (P.erase p) (fun x => (gaps G Q x).card) rm
  have zero : (∑ x∈(P.erase p).erase r,(gaps G Q x).card)=0 := by omega
  have single : (gaps G Q r).card=1 := by omega
  obtain ⟨q,qm⟩ := card_pos.mp hr
  have big := force r (mem_erase.mp rm).2 q qm single
  have subset : gaps G P q⊆{p,r} := by
    intro i im
    obtain ⟨iP,nqi⟩ := mem_sdiff.mp im
    by_contra absent
    have neq : i≠p ∧ i≠r := by simpa using absent
    have h := sum_eq_zero_iff.mp zero i (mem_erase.mpr ⟨neq.2,mem_erase.mpr ⟨neq.1,iP⟩⟩)
    have item : q∈gaps G Q i := mem_sdiff.mpr ⟨(mem_sdiff.mp qm).1,
      fun e => nqi ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm)⟩
    have pos := card_pos.mpr ⟨q,item⟩
    omega
  have limit := (card_le_card subset).trans (card_insert_le ..)
  rw [card_singleton] at limit
  omega

/-- In any bipartition of a twelve-edge residual of a counterexample, the
four missing pairs are exactly the product of two two-element sets. -/
theorem adjacent_sevens_twelve_bipartite_square_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → (∀ i∈P,∀ j∈P,¬G.Adj i j) →
      (∀ i∈Q,∀ j∈Q,¬G.Adj i j) → P.card=4 ∧ Q.card=4 ∧
      ∃ A⊆P,∃ B⊆Q,A.card=2 ∧ B.card=2 ∧
        ((P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2)=A ×ˢ B := by
  classical
  intro F size P Q cover dis ip iq
  obtain ⟨bound,_,balance⟩ := LastStar.adjacent_sevens_twelve_four_bound_86 G sat order mass cap uv du dv bad size
  obtain ⟨pc,qc⟩ := balance P Q cover dis ip iq
  have rev := (union_comm Q P).trans cover
  have width (z : V) := bound (mask G F z) inter_subset_right (fun i im j jm =>
    neighbor_independent G sat.prop z i j (mem_inter.mp im).1 (mem_inter.mp jm).1)
  have force (S T : Finset V) (join : S∪T=F) (sep : Disjoint S T) (iS : Independent G S)
      (iT : Independent G T) (sc : S.card=4) (tc : T.card=4) (s : V) (sm : s∈S)
      (t : V) (tm : t∈gaps G T s) (one : (gaps G T s).card=1) : 3≤(gaps G S t).card :=
    leaf G sat order mass cap uv du dv F rfl width S T join sep iS iT sc tc sm tm one
  have cap3 (S T : Finset V) (join : S∪T=F) (sep : Disjoint S T) (iT : Independent G T)
      (s : V) (sm : s∈S) : (gaps G T s).card≤3 := by
    let R := gaps G T s
    have sub : insert s R⊆F := insert_subset (join ▸ mem_union_left _ sm)
      (Subset.trans sdiff_subset (join ▸ subset_union_right))
    have independent : Independent G (insert s R) := by
      intro i im j jm ij
      have no (t : V) (tm : t∈R) : ¬G.Adj s t := fun e => (mem_sdiff.mp tm).2 ((G.mem_neighborFinset _ _).mpr e)
      rcases mem_insert.mp im with e|m <;> rcases mem_insert.mp jm with f|n
      · exact ij.ne (e.trans f.symm)
      · exact no j n (e ▸ ij)
      · exact no i m (f ▸ ij.symm)
      · exact iT i (mem_sdiff.mp m).1 j (mem_sdiff.mp n).1 ij
    have small := bound _ sub independent
    rw [card_insert_of_notMem (show s∉R from fun h => Finset.disjoint_left.mp sep sm (mem_sdiff.mp h).1)] at small
    change R.card≤3
    omega
  have inside := volume_union G P Q dis
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [cover,vol,size,independent_zero G P ip,independent_zero G Q iq] at inside
  have totalsP := PairCharge.count_missing G P Q
  have totalsQ := PairCharge.count_missing G Q P
  rw [pc,qc,←internal_sum G Q P] at totalsP
  rw [pc,qc] at totalsQ
  have tp : (∑ x∈P,(gaps G Q x).card)=4 := by unfold gaps; omega
  have tq : (∑ x∈Q,(gaps G P x).card)=4 := by unfold gaps; omega
  have f := force P Q cover dis ip iq pc qc
  have g := force Q P rev dis.symm iq ip qc pc
  have degreeP := no_three G P Q tp (cap3 P Q cover dis iq) f
  have degreeQ := no_three G Q P tq (cap3 Q P rev dis.symm ip) g
  let support (S T : Finset V) := S.filter (fun x => 0<(gaps G T x).card)
  have count (S T : Finset V) (total : (∑ x∈S,(gaps G T x).card)=4)
      (maximum : ∀ x∈S,(gaps G T x).card≤2) (other : ∀ y∈T,(gaps G S y).card≤2)
      (high : ∀ x∈S,∀ y∈gaps G T x,(gaps G T x).card=1 → 3≤(gaps G S y).card) :
      (support S T).card=2 := by
    have two (x : V) (xm : x∈support S T) : (gaps G T x).card=2 := by
      obtain ⟨xs,xpos⟩ := mem_filter.mp xm
      obtain ⟨y,ym⟩ := card_pos.mp xpos
      have := high x xs y ym
      have := other y (mem_sdiff.mp ym).1
      have := maximum x xs
      omega
    have tally : (∑ x∈support S T,(gaps G T x).card)=(∑ x∈S,(gaps G T x).card) := by
      apply sum_subset (filter_subset ..)
      intro x xs notIn
      have : ¬0<(gaps G T x).card := fun h => notIn (mem_filter.mpr ⟨xs,h⟩)
      omega
    rw [sum_congr rfl two,sum_const,Nat.nsmul_eq_mul,total] at tally
    omega
  let A := support P Q
  let B := support Q P
  have ac : A.card=2 := count P Q tp degreeP degreeQ f
  have bc : B.card=2 := count Q P tq degreeQ degreeP g
  let H := (P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2
  have holes := DenseThirteen.count_holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at holes
  rw [pc,qc,←internal_sum G Q P] at holes
  have hc : H.card=4 := by omega
  have sub : H⊆A ×ˢ B := by
    intro e em
    obtain ⟨m,missing⟩ := mem_filter.mp em
    obtain ⟨p,q⟩ := mem_product.mp m
    exact mem_product.mpr ⟨mem_filter.mpr ⟨p,card_pos.mpr ⟨e.2,mem_sdiff.mpr ⟨q,
      fun h => missing ((G.mem_neighborFinset _ _).mp h)⟩⟩⟩,mem_filter.mpr ⟨q,card_pos.mpr ⟨e.1,mem_sdiff.mpr ⟨p,
      fun h => missing ((G.mem_neighborFinset _ _).mp h).symm⟩⟩⟩⟩
  exact ⟨pc,qc,A,filter_subset ..,B,filter_subset ..,ac,bc,eq_of_subset_of_card_le sub (by rw [card_product,ac,bc,hc])⟩

#print axioms adjacent_sevens_twelve_bipartite_square_86

-- Without a row seeing all four corners, a row seeing both ends of a
-- missing pair has width at most three. Neither side profile can pay for this.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem noNarrow : ∀ (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 6 6 4 4 3 a.val c.val k.val l.val=false := by
  intro dp dq
  fin_cases dp <;> fin_cases dq <;> decide +kernel

/-- In the remaining bipartite shape all four endpoints of missing pairs
are exactly the residual neighbors of one vertex on a root side. -/
theorem adjacent_sevens_twelve_square_common_neighbor_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → (∀ i∈P,∀ j∈P,¬G.Adj i j) →
      (∀ i∈Q,∀ j∈Q,¬G.Adj i j) →
      ∃ A⊆P,∃ B⊆Q,A.card=2 ∧ B.card=2 ∧
        ((P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2)=A ×ˢ B ∧
        ∃ z∈(G.neighborFinset u∪G.neighborFinset v)\{u,v},G.neighborFinset z∩F=A∪B := by
  classical
  intro F size P Q cover dis ip iq
  obtain ⟨pc,qc,A,ap,B,bq,ac,bc,holes⟩ :=
    adjacent_sevens_twelve_bipartite_square_86 G sat order mass cap uv du dv bad size P Q cover dis ip iq
  refine ⟨A,ap,B,bq,ac,bc,holes,?_⟩
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<B.card by omega)
  have pP := ap pm
  have qQ := bq qm
  have missing (i : V) (iP : i∈P) (j : V) (jQ : j∈Q) : ¬G.Adj i j ↔ i∈A ∧ j∈B := by
    have eq := Finset.ext_iff.mp holes (i,j)
    simpa [iP,jQ] using eq
  have gap : ¬G.Adj p q := (missing p pP q qQ).mpr ⟨pm,qm⟩
  have row : gaps G Q p=B := by
    ext i
    constructor
    · intro m
      obtain ⟨iQ,miss⟩ := mem_sdiff.mp m
      exact ((missing p pP i iQ).mp (fun e => miss ((G.mem_neighborFinset _ _).mpr e))).2
    · intro m
      exact mem_sdiff.mpr ⟨bq m,fun e => (missing p pP i (bq m)).mpr ⟨pm,m⟩ ((G.mem_neighborFinset _ _).mp e)⟩
  have col : gaps G P q=A := by
    ext i
    constructor
    · intro m
      obtain ⟨iP,miss⟩ := mem_sdiff.mp m
      exact ((missing i iP q qQ).mp (fun e => miss ((G.mem_neighborFinset _ _).mpr e.symm))).1
    · intro m
      exact mem_sdiff.mpr ⟨ap m,fun e => (missing i (ap m) q qQ).mpr ⟨m,qm⟩ ((G.mem_neighborFinset _ _).mp e).symm⟩
  have pd := neighbor_size G P Q F cover dis ip pP
  have qd := neighbor_size G Q P F ((union_comm ..).trans cover) dis.symm iq qQ
  rw [row,bc,qc] at pd
  rw [col,ac,pc] at qd
  have allFour : (A∪B).card=4 := by rw [card_union_of_disjoint (dis.mono ap bq),ac,bc]
  have pf : p∈F := cover ▸ mem_union_left _ pP
  have nonRoots : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
  have rootSide (z : V) (zp : G.Adj z p) (zq : G.Adj z q) :
      z∈(G.neighborFinset u∪G.neighborFinset v)\{u,v} := by
    have out : z∉F := fun m => (mem_union.mp (cover.symm ▸ m)).elim
      (fun zP => ip z zP p pP zp) (fun zQ => iq z zQ q qQ zq)
    have central := not_not.mp (fun n => out (mem_compl.mpr n))
    refine mem_sdiff.mpr ⟨central,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact nonRoots.1 zp
    · exact nonRoots.2 zp
  have sub (z : V) (zp : G.Adj z p) (zq : G.Adj z q) : mask G F z⊆A∪B := by
    intro i im
    have avoid (s : V) (zs : G.Adj z s) : i∉G.neighborFinset s := fun si =>
      neighbor_independent G sat.prop z s i ((G.mem_neighborFinset _ _).mpr zs) (mem_inter.mp im).1
        ((G.mem_neighborFinset _ _).mp si)
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
    · exact mem_union_left _ (col ▸ (mem_sdiff.mpr ⟨iP,avoid q zq⟩ : i∈gaps G P q))
    · exact mem_union_right _ (row ▸ (mem_sdiff.mpr ⟨iQ,avoid p zp⟩ : i∈gaps G Q p))
  by_contra absent
  have narrow (z : V) (zp : G.Adj z p) (zq : G.Adj z q) : (mask G F z).card≤3 := by
    have smaller := card_lt_card (ssubset_of_subset_of_ne (sub z zp zq)
      (fun eq => absent ⟨z,rootSide z zp zq,eq⟩))
    omega
  have upper := (LastStar.adjacent_sevens_twelve_four_bound_86 G sat order mass cap uv du dv bad size).1
  have width (z : V) := upper (mask G F z) inter_subset_right (fun i im j jm =>
    neighbor_independent G sat.prop z i j (mem_inter.mp im).1 (mem_inter.mp jm).1)
  obtain ⟨dp,dq,a,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl P Q cover dis ip iq
    pP qQ gap 4 4 3 (fun z _ => width z) (fun z _ => width z) narrow
  rw [show 8-(mask G F p).card=6 by omega,show 8-(mask G F q).card=6 by omega,noNarrow] at ok
  contradiction

#print axioms adjacent_sevens_twelve_square_common_neighbor_86

end SquareHoles
end Erdos23AdjacentNine
