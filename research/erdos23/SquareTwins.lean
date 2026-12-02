import SquareTwo

/-! At deficit two, two isolated common nonneighbours force a 17-edge cut. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareTwins
open private mask mask_add mask_disjoint internal_sum neighbor_independent Independent
  FiveHighParts.induced_volume from AdjacentNine
open private SquareThree.alpha SquareThree.add_isolates from SquareThree
open private HubStar.root_sizes from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Removing the endpoints of a square edge still leaves an edge. Hence
-- every independent four-set in R meets at least one of those endpoints.
private theorem partner (ht : G.CliqueFree 3) (R C : Finset V) (six : R.card=6) (cr : C⊆R)
    (reg : ∀ r∈C,(mask G R r).card=2) (closed : ∀ r∈C,mask G R r⊆C)
    (r : V) (rc : r∈C) : ∃ t∈C,∀ x,(mask G R x).card=4 → G.Adj x r ∨ G.Adj x t := by
  classical
  obtain ⟨t,y,ty,pair⟩ := card_eq_two.mp (reg r rc)
  have tr : t∈mask G R r := pair ▸ mem_insert_self _ _
  have yr : y∈mask G R r := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have rt := (G.mem_neighborFinset _ _).mp (mem_inter.mp tr).1
  have ry := (G.mem_neighborFinset _ _).mp (mem_inter.mp yr).1
  have yc := closed r rc yr
  have ex : ∃ j∈mask G R y,j≠r := by
    by_contra! h
    have sub : mask G R y⊆{r} := fun j jm => mem_singleton.mpr (h j jm)
    have c := card_le_card sub
    rw [reg y yc,card_singleton] at c; omega
  obtain ⟨j,jm,jr⟩ := ex
  have yj := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
  have jt : j≠t := fun h => neighbor_independent G ht r y t (mem_inter.mp yr).1 (mem_inter.mp tr).1 (h ▸ yj)
  refine ⟨t,closed r rc tr,?_⟩
  intro x four
  by_contra! no
  let K : Finset V := {r,t}
  have rR : r∈R := cr rc
  have kr : K⊆R := insert_subset rR (singleton_subset_iff.mpr (mem_inter.mp tr).2)
  have sub : mask G R x⊆R\K := by
    intro s sm
    refine mem_sdiff.mpr ⟨(mem_inter.mp sm).2,?_⟩
    intro sk
    rcases mem_insert.mp sk with h|h
    · exact no.1 (h ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1)
    · exact no.2 (mem_singleton.mp h ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1)
  have eq := eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset kr,six,show K.card=2 from card_pair rt.ne,four])
  have yk : y∈R\K := mem_sdiff.mpr ⟨(mem_inter.mp yr).2,by simp [K,ry.ne.symm,ty.symm]⟩
  have jk : j∈R\K := mem_sdiff.mpr ⟨(mem_inter.mp jm).2,by simp [K,jr,jt]⟩
  exact neighbor_independent G ht x y j (mem_inter.mp (eq.symm ▸ yk : y∈mask G R x)).1
    (mem_inter.mp (eq.symm ▸ jk : j∈mask G R x)).1 yj

-- F records missing cross edges between the two independent root sides.
private def crossG (A B : Finset V) : SimpleGraph V where
  Adj x y := ((x∈A ∧ y∈B) ∨ (x∈B ∧ y∈A)) ∧ x≠y ∧ ¬G.Adj x y
  symm := by constructor; rintro x y ⟨h,ne,no⟩; exact ⟨h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm),ne.symm,fun e => no e.symm⟩
  loopless := ⟨fun _ p => p.2.1 rfl⟩

private theorem row_price {A B : Finset V} (sep : Disjoint A B) {x : V} (xa : x∈A) :
    mask (crossG G A B) (A∪B) x=B\G.neighborFinset x := by
  classical
  ext y
  simp only [mask,mem_inter,mem_sdiff,SimpleGraph.mem_neighborFinset,mem_union]
  change ((((x∈A ∧ y∈B) ∨ (x∈B ∧ y∈A)) ∧ x≠y ∧ ¬G.Adj x y) ∧ _) ↔ _
  have xb := Finset.disjoint_left.mp sep xa
  exact ⟨fun p => ⟨(p.1.1.resolve_right (fun h => xb h.1)).2,p.1.2.2⟩,
    fun p => ⟨⟨Or.inl ⟨xa,p.1⟩,fun eq => xb (eq ▸ p.1),p.2⟩,Or.inr p.1⟩⟩

omit [Fintype V] in
private theorem cross_swap (A B : Finset V) : crossG G A B=crossG G B A := by
  ext x y
  change ((_ ∨ _) ∧ _ ∧ _) ↔ ((_ ∨ _) ∧ _ ∧ _)
  rw [or_comm]

-- For an outside missing pair a,b, r is its common square corner and
-- t is the adjacent corner from partner. Every extra miss away from
-- {a,b} would force a third unit of deficit.
private theorem locked (F : SimpleGraph V) (N X : Finset V) (k d : V → ℕ)
    (ns : N.card=8) (pay : ∑ n∈N,d n≤2) (a b r t : V)
    (tc : (mask G N t).card≤6)
    (size : ∀ n∈N,(mask F X n).card+4=k n+d n)
    (width : ∀ n∈N,k n≤4)
    (meet : ∀ n∈N,k n=4 → G.Adj n r ∨ G.Adj n t)
    (hit : ∀ n∈N,G.Adj n r → ∃ y∈mask F X n,y=a ∨ y=b) :
    (∑ n∈N,d n)=2 ∧ ∀ n∈N,∀ x∈mask F X n,x=a ∨ x=b := by
  classical
  let h (n : V) : ℕ := if G.Adj n t then 1 else 0
  have cost (n) (nn : n∈N) :
      1≤d n+h n ∧ (∀ x∈mask F X n,x≠a → x≠b → 1<d n+h n) := by
    have eq := size n nn
    have w := width n nn
    have z (x) (xm : x∈mask F X n) : 1≤(mask F X n).card := card_pos.mpr ⟨x,xm⟩
    by_cases nr : G.Adj n r
    · obtain ⟨y,ym,e⟩ := hit n nn nr
      have := z y ym
      refine ⟨by omega,?_⟩
      intro x xm xa xb
      have xy : x≠y := by rcases e with rfl|rfl <;> assumption
      have ub := card_le_card (insert_subset xm (singleton_subset_iff.mpr ym))
      rw [card_pair xy] at ub; omega
    · by_cases nt : G.Adj n t
      · have hh : h n=1 := if_pos nt
        exact ⟨by omega,fun x xm _ _ => by have := z x xm; omega⟩
      · have ne : k n≠4 := fun e => (meet n nn e).elim nr nt
        exact ⟨by omega,fun x xm _ _ => by have := z x xm; omega⟩
  have count : (∑ n∈N,h n)=(mask G N t).card := by
    simp only [h,sum_boole,Nat.cast_id]
    congr 1
    ext n
    simp [mask,G.adj_comm n t,and_comm]
  have low := sum_le_sum (s:=N) (f:=fun _ => (1:ℕ)) (fun n nn => (cost n nn).1)
  rw [sum_const,ns,Nat.nsmul_eq_mul,sum_add_distrib,count] at low
  refine ⟨by omega,?_⟩
  intro n nn x xm
  by_contra! ne
  have strict := sum_lt_sum (s:=N) (f:=fun _ => (1:ℕ)) (fun s sm => (cost s sm).1)
    ⟨n,nn,(cost n nn).2 x xm ne.1 ne.2⟩
  rw [sum_const,ns,Nat.nsmul_eq_mul,sum_add_distrib,count] at strict
  omega

-- If one star covers all remaining edges, its centre bounds their volume.
private theorem star_volume (F : SimpleGraph V) (X : Finset V) (t : V) (tx : t∈X)
    (star : ∀ a∈X,∀ b∈X,F.Adj a b → t=a ∨ t=b) :
    (∑ a∈X,(mask F X a).card)≤2*(mask F X t).card := by
  classical
  let Y := X.erase t
  have rows (a) (am : a∈Y) : mask F Y a=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b bm
    have e := star a (mem_erase.mp am).2 b (mem_erase.mp (mem_inter.mp bm).2).2
      ((F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1)
    exact e.elim (fun eq => (mem_erase.mp am).1 eq.symm) (fun eq => (mem_erase.mp (mem_inter.mp bm).2).1 eq.symm)
  have part : {t}∪Y=X := by simp [Y,tx]
  have sep : Disjoint {t} Y := disjoint_singleton_left.mpr (notMem_erase _ _)
  have sy := internal_sum F Y {t}
  rw [sum_singleton] at sy
  have e := sum_congr (s₁:=Y) rfl fun a am => mask_add F a {t} Y sep
  simp only [part,sum_add_distrib] at e
  have zero := sum_congr (s₁:=Y) rfl fun a am => congrArg card (rows a am)
  rw [card_empty,sum_const_zero] at zero
  rw [←part,sum_union sep,sum_singleton,part]
  have le := card_le_card (inter_subset_inter_left (s:=F.neighborFinset t) (erase_subset t X))
  change (mask F Y t).card≤(mask F X t).card at le
  omega

/-- Two isolated vertices in a four-edge residual at deficit two imply
a cut with at most seventeen monochromatic edges. -/
theorem two_isolates_deficit_two_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=2 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four two z zr w wr zw iz iw
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let W := A∪B
  let N := G.neighborFinset z
  let X := W\N
  let F := crossG G A B
  let k (i : V) := (mask G R i).card
  let d (i : V) := 8-G.degree i
  let I : Finset V := {z,w}
  let C := R\I
  obtain ⟨twins,dz,_,la,lb⟩ := SquareTwo.twin_isolates G sat order mass cap uv six four two bad z zr w wr zw iz iw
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
  have outer_width (x) (xm : x∈X) : k x≤2 := by
    apply bound
    apply Finset.disjoint_left.mpr
    intro i im h
    have xi := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
    apply (mem_sdiff.mp xm).2
    rcases mem_insert.mp im with rfl|e
    · exact xi
    · rw [show N=G.neighborFinset w from twins]; exact mem_singleton.mp e ▸ xi
  have whole : W∪R=univ := union_compl _
  have volR : ∑ r∈R,k r=8 := by
    have e := FiveHighParts.induced_volume G R; rw [four] at e; exact e
  have row (x) : (mask G W x).card+k x+d x=8 := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [whole] at h
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap x
    dsimp only [k,d,mask]; omega
  have volW : ∑ x∈W,k x=38 := by
    have e := sum_congr (s₁:=R) rfl fun r _ => row r
    rw [sum_add_distrib,sum_add_distrib,volR,show (∑ r∈R,d r)=2 from two,
      sum_const,six,Nat.nsmul_eq_mul,internal_sum G R W] at e
    change _+8+2=6*8 at e; dsimp only [k]; omega
  have budget : ∑ x∈W,d x=2 := by
    have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
    have e := sum_union (f:=d) (show Disjoint W R from disjoint_compl_right)
    rw [whole,show (∑ r∈R,d r)=2 from two] at e
    dsimp only [d] at e ⊢; omega
  have pay : (∑ n∈N,d n)≤2 := budget ▸ sum_le_sum_of_subset (f:=d) nW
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
      rw [show mask F W x=_ from row_price G sep xa]; omega
    · rw [onside v xb,card_empty,add_zero] at all
      have e := card_sdiff_add_card_inter A (G.neighborFinset x)
      rw [inter_comm,ac] at e
      change _+(mask G A x).card=8 at e
      rw [show F=crossG G B A from cross_swap G A B,show W=B∪A from union_comm _ _,
        row_price G sep.symm xb]; omega
  have core (x) (xn : x∈N) : (mask F N x).card=4 := by
    have free (y) (yn : y∈N) : ¬G.Adj x y := neighbor_independent G sat.prop z x y xn yn
    have eq (S T : Finset V) (st : Disjoint S T) (xs : x∈S) (f : F=crossG G S T) : mask F N x=N∩T := by
      ext y
      simp only [mask,mem_inter,F.mem_neighborFinset]
      rw [f]
      change (_ ∧ x≠y ∧ ¬G.Adj x y) ∧ y∈N ↔ _
      exact ⟨fun p => ⟨p.2,(p.1.1.resolve_right (fun q => Finset.disjoint_left.mp st xs q.1)).2⟩,
        fun p => ⟨⟨Or.inl ⟨xs,p.2⟩,fun h => Finset.disjoint_left.mp st xs (h ▸ p.2),free y p.1⟩,p.1⟩⟩
    rcases mem_union.mp (nW xn) with xa|xb
    · rw [eq A B sep xa rfl]; exact lb
    · rw [eq B A sep.symm xb (cross_swap G A B)]; exact la
  have split (x) : (mask F N x).card+(mask F X x).card=(mask F W x).card := by
    rw [←mask_add F x N X nx,allW]
  have costs (n) (nn : n∈N) : (mask F X n).card+4=k n+d n := by
    have e := split n; rw [core n nn,price n (nW nn)] at e; omega
  have mixed : (∑ n∈N,(mask F X n).card)≤2 := (sum_le_sum (fun n nn => show (mask F X n).card≤d n by
    have := costs n nn; have := width n; omega)).trans pay
  have outside : 4≤∑ a∈X,(mask F X a).card := by
    have h := sum_congr (s₁:=W) rfl fun x xm => price x xm
    rw [sum_add_distrib,volW,budget,←allW,sum_union nx] at h
    have p := sum_congr (s₁:=N) rfl fun n nn => split n
    have q := sum_congr (s₁:=X) rfl fun x _ => split x
    rw [sum_add_distrib,internal_sum F X N] at q
    rw [sum_add_distrib,sum_congr rfl core,sum_const,ns,Nat.nsmul_eq_mul] at p
    rw [allW] at h
    omega
  have lockedge (a) (ax : a∈X) (b) (bx : b∈X) (edge : F.Adj a b) :
      (∑ n∈N,d n)=2 ∧
      (∀ n∈N,∀ x∈mask F X n,x=a ∨ x=b) ∧
      ∃ n∈N,(mask F X n).Nonempty := by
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
      apply (mem_sdiff.mp ax).2
      rcases mem_insert.mp ri with h|h
      · change a∈G.neighborFinset z; exact h ▸ an
      · rw [show N=G.neighborFinset w from twins]; exact mem_singleton.mp h ▸ an
    obtain ⟨t,tc,meet⟩ := partner G sat.prop R C six cr regular closed r rc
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
    obtain ⟨paid,lock⟩ := locked G F N X k d ns pay a b r t ceil costs (fun n _ => width n) (fun n _ => meet n) hit
    refine ⟨paid,lock,?_⟩
    have rz : z≠r := fun eq => (mem_sdiff.mp rc).2 (eq ▸ mem_insert_self _ _)
    have nor : ¬G.Adj z r := off z (mem_insert_self _ _) r rr
    obtain ⟨n,zn,rn⟩ := SixCycleCut.nonedge_common G sat rz nor
    have nn := (G.mem_neighborFinset _ _).mpr zn
    obtain ⟨j,jm,_⟩ := hit n nn rn.symm
    exact ⟨n,nn,j,jm⟩
  have first : ∃ a∈X,(mask F X a).Nonempty := by
    by_contra! h
    have e := sum_congr (s₁:=X) rfl (fun a ax => congrArg card (h a ax))
    simp only [card_empty,sum_const_zero] at e; omega
  obtain ⟨a,ax,b,bm⟩ := first
  obtain ⟨paid,_,n,nn,t,tm⟩ := lockedge a ax b (mem_inter.mp bm).2 ((F.mem_neighborFinset _ _).mp (mem_inter.mp bm).1)
  have tx := (mem_inter.mp tm).2
  have star := star_volume F X t tx fun i hi j hj ij => (lockedge i hi j hj ij).2.1 n nn t tm
  have sumX := sum_union (f:=d) nx
  rw [allW,budget,paid] at sumX
  have dt := single_le_sum (s:=X) (f:=d) (fun _ _ => Nat.zero_le _) tx
  have tk := outer_width t tx
  have charge := split t
  rw [price t (mem_sdiff.mp tx).1] at charge
  have npos : 0<(mask F N t).card := card_pos.mpr ⟨n,mem_inter.mpr
    ⟨(F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (mem_inter.mp tm).1).symm,nn⟩⟩
  omega

#print axioms two_isolates_deficit_two_cut

/-- Only residual deficits zero and one remain for this shape. -/
theorem two_isolates_deficit_at_most_one (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (∑ x∈R,(8-G.degree x))≤1 := by
  intro R six four bad z zr w wr zw iz iw
  have h := SquareThree.two_isolates_deficit_at_most_two G sat order mass cap uv six four bad z zr w wr zw iz iw
  change (∑ x∈R,(8-G.degree x))≤2 at h
  rcases h.lt_or_eq with low|eq
  · exact Nat.le_of_lt_succ low
  · exact (bad (two_isolates_deficit_two_cut G sat order mass cap uv six four eq z zr w wr zw iz iw)).elim

#print axioms two_isolates_deficit_at_most_one
end Erdos23AdjacentNine.SquareTwins
