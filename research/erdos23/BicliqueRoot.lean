import SixDoubleStar

/-! The seventeen-edge cut for a six-edge residual graph at zero deficit,
and the degree profile of any remaining obstruction. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
-- The four intersections of the central bipartitions. Read the arguments
-- as the numbers of neighbors of one residual isolate in AL, AR, BL, BR.
private def allowedProfile (a i j k l : ℕ) : Bool :=
  !(decide (1≤a ∧ a≤3 ∧ i≤a ∧ j≤5-a ∧ k≤5-a ∧ l≤1+a ∧ i+j+k+l=8) &&
    decide (9+i*l+k*j ≤ a*(1+a)+(5-a)*(5-a)) &&
    decide (i*(8-(6+((1+a)-l)))≤1 ∧ j*(8-(7+((5-a)-k)))≤1 ∧ k*(8-(7+((5-a)-j)))≤1)) ||
    decide (a=1 ∧ i=0 ∧ a*(1+a)+(5-a)*(5-a)≤9+i*l+k*j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem checked_profiles : ∀ a i j k l : Fin 7,allowedProfile a.val i.val j.val k.val l.val=true := by decide +kernel

private theorem only_profile (a i j k l : ℕ)
    (sizes : i≤a ∧ j≤5-a ∧ k≤5-a ∧ l≤1+a) (total : i+j+k+l=8)
    (edges : 9+i*l+k*j ≤ a*(1+a)+(5-a)*(5-a))
    (x : i*(8-(6+((1+a)-l)))≤1) (y : j*(8-(7+((5-a)-k)))≤1)
    (z : k*(8-(7+((5-a)-j)))≤1)
    (range : 1≤a ∧ a≤3) : a=1 ∧ i=0 ∧ a*(1+a)+(5-a)*(5-a)≤9+i*l+k*j := by
  have test := checked_profiles ⟨a,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩
  change allowedProfile a i j k l=true at test
  simpa [allowedProfile,sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,range.1,range.2,total,edges,x,y,z] using test

open scoped Classical
open private mask mask_disjoint Independent neighbor_independent residual_edge_frame internal_sum volume_union
  independent_zero FiveHighParts.induced_volume from AdjacentNine
open private central_fifteen from SixDoubleStar
open private biclique_row neighborhood_antichain from BicliqueIsolates

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem root_sides (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) :
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    U∪D=C ∧ Disjoint U D ∧ U.card=6 ∧ D.card=6 ∧ Independent G U ∧ Independent G D := by
  classical
  intro C U D
  let N (i : V) := G.neighborFinset i
  have split : U∪D=C := by
    ext i
    by_cases iu : i=u
    · subst i; simp [U,D,C]
    by_cases iv : i=v
    · subst i; simp [U,D,C]
    simp [U,D,C,iu,iv]
  have free (j) : Independent G (N j) := fun x xm y ym => neighbor_independent G ht j x y xm ym
  have ind (j r : V) : Independent G ((N j).erase r) := fun x xm y ym => free j x (mem_erase.mp xm).2 y (mem_erase.mp ym).2
  have six (j r : V) (jr : G.Adj j r) (dj : G.degree j=7) : ((N j).erase r).card=6 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr jr),G.card_neighborFinset_eq_degree,dj]
  have apart : Disjoint U D := by
    have d : Disjoint (N u) (N v) := by simpa [N,mask] using mask_disjoint G ht univ uv
    exact d.mono (erase_subset ..) (erase_subset ..)
  exact ⟨split,apart,six u v uv du,six v u uv.symm dv,ind u v,ind v u⟩

-- The six vertices on either root side count all central edges.
private theorem side_volume {n : ℕ} {C S R : Finset V} (split : R∪S=C) (ds : Disjoint R S)
    (ir : Independent G R) (is' : Independent G S) (edges : (G.induce (C:Set V)).edgeFinset.card=n) :
    (∑ i∈S,(mask G R i).card)=n := by
  have vol := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  have join := volume_union G R S ds
  rw [split,vol,edges,independent_zero G _ ir,independent_zero G _ is'] at join
  omega

-- If an independent eight-set T contained h, its four missing vertices
-- would be precisely the two neighbors of h in A and its two in B.
-- On the root side of h this allows at most 4 + 5*2 = 14 edges.
private theorem exceptional_outside_eight {C A B T S R : Finset V} {h : V}
    (cc : C.card=12) (sc : S.card=6) (hm : h∈S)
    (split : R∪S=C) (is' : Independent G S)
    (count : 15≤∑ i∈S,(mask G R i).card)
    (asub : A⊆C) (bsub : B⊆C) (sep : Disjoint A B)
    (miss : C\(A∪B)={h}) (ia : Independent G A) (ib : Independent G B)
    (ha : 2≤(mask G A h).card) (hb : 2≤(mask G B h).card)
    (ts : T⊆C) (tc : T.card=8) (it : Independent G T) : h∉T := by
  classical
  intro ht
  let P := mask G A h
  let Q := mask G B h
  have apart : Disjoint P Q := sep.mono inter_subset_right inter_subset_right
  have psub : P⊆C\T := fun j jm => mem_sdiff.mpr ⟨asub (mem_inter.mp jm).2,fun jt =>
    it h ht j jt ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have qsub : Q⊆C\T := fun j jm => mem_sdiff.mpr ⟨bsub (mem_inter.mp jm).2,fun jt =>
    it h ht j jt ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have dcard : (C\T).card=4 := by rw [card_sdiff_of_subset ts,cc,tc]
  have tally := card_le_card (union_subset psub qsub)
  rw [card_union_of_disjoint apart,dcard] at tally
  change 2≤P.card at ha
  change 2≤Q.card at hb
  have pc : P.card=2 := by omega
  have qc : Q.card=2 := by omega
  have cover : P∪Q=C\T := eq_of_subset_of_card_le (union_subset psub qsub) (by rw [card_union_of_disjoint apart,dcard,pc,qc])
  have non (j) (jm : j∈P∪Q) : j∈G.neighborFinset h :=
    (mem_union.mp jm).elim (fun m => (mem_inter.mp m).1) (fun m => (mem_inter.mp m).1)
  have st : S⊆T := by
    intro j jm
    by_contra out
    have m : j∈C\T := mem_sdiff.mpr ⟨split ▸ mem_union_right R jm,out⟩
    exact is' h hm j jm ((G.mem_neighborFinset _ _).mp (non j (cover.symm ▸ m)))
  have sub (i) (im : i∈S) : mask G R i⊆P∪Q := by
    intro j jm
    exact cover.symm ▸ mem_sdiff.mpr ⟨split ▸ mem_union_left S (mem_inter.mp jm).2,fun jt =>
      it i (st im) j jt ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have ub := card_le_card (sub h hm)
  rw [card_union_of_disjoint apart,pc,qc] at ub
  have low (i) (im : i∈S.erase h) : (mask G R i).card≤2 := by
    have m := (mem_erase.mp im).2
    have inC : i∈C := split ▸ mem_union_right R m
    have ab : i∈A∪B := by
      by_contra no
      have one : i∈C\(A∪B) := mem_sdiff.mpr ⟨inC,no⟩
      exact (mem_erase.mp im).1 (mem_singleton.mp (miss ▸ one))
    rcases mem_union.mp ab with a|b
    · apply le_trans (card_le_card (t:=Q) _) qc.le
      intro j jm
      exact (mem_union.mp (sub i m jm)).resolve_left fun jp => ia i a j (mem_inter.mp jp).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    · apply le_trans (card_le_card (t:=P) _) pc.le
      intro j jm
      exact (mem_union.mp (sub i m jm)).resolve_right fun jq => ib i b j (mem_inter.mp jq).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
  have bound := sum_le_sum (s:=S.erase h) low
  rw [sum_const,card_erase_of_mem hm,sc,Nat.nsmul_eq_mul] at bound
  have sum := sum_erase_add (s:=S) (fun i => (mask G R i).card) hm
  omega

/-- In the remaining zero-deficit case some central vertex sees no residual
vertex at all. The argument does not require maximal triangle-freeness. -/
theorem adjacent_sevens_six_full_empty_central_row_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∃ h∈C,G.neighborFinset h∩F=∅ := by
  classical
  intro F C size df
  obtain ⟨X,xf,Y,yf,dis,xc,yc,ic,shape⟩ := adjacent_sevens_six_full_biclique_86 G ht order mass cap uv du dv bad size df
  let A := X.biUnion (fun i => G.neighborFinset i∩C)
  let B := Y.biUnion (fun i => G.neighborFinset i∩C)
  obtain ⟨_,_,sep,tx,ty,h,miss,ha,hb⟩ := adjacent_sevens_six_full_twin_classes_86 G ht order mass cap uv du dv bad size df X xf Y yf dis xc yc ic shape
  change C\(A∪B)={h} at miss
  have hm : h∈C\(A∪B) := miss.symm ▸ mem_singleton_self h
  have hc := (mem_sdiff.mp hm).1
  have off := (mem_sdiff.mp hm).2
  have full (i) (im : i∈F) : G.degree i=8 := by have := (sum_eq_zero_iff.mp df) i im; have := cap i; omega
  have edges := central_fifteen G ht order mass cap uv du dv size full
  let N (i : V) := G.neighborFinset i
  let U := (N u).erase v
  let D := (N v).erase u
  obtain ⟨split,apart,uc,dc,iu,id⟩ := root_sides G ht uv du dv
  change U∪D=C at split
  have free (j) : Independent G (N j) := fun x xm y ym => neighbor_independent G ht j x y xm ym
  have asub : A⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  have bsub : B⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  change ∀ j∈X,N j=A∪Y at tx
  change ∀ j∈Y,N j=B∪X at ty
  have ia : Independent G A := fun j jm k km => free x j ((tx x xm).symm ▸ mem_union_left _ jm) k ((tx x xm).symm ▸ mem_union_left _ km)
  have ib : Independent G B := fun j jm k km => free y j ((ty y ym).symm ▸ mem_union_left _ jm) k ((ty y ym).symm ▸ mem_union_left _ km)
  have frame := residual_edge_frame G ht order cap uv du dv
  have cc : C.card=12 := frame.2.1
  refine ⟨h,hc,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro z zm
  have zf : z∈F := (mem_inter.mp zm).2
  have hz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
  have zh := (G.mem_neighborFinset _ _).mpr hz.symm
  have out : z∉X∪Y := by
    intro t
    rcases mem_union.mp t with t|t
    · exact off (mem_union_left _ (mem_biUnion.mpr ⟨z,t,mem_inter.mpr ⟨zh,hc⟩⟩))
    · exact off (mem_union_right _ (mem_biUnion.mpr ⟨z,t,mem_inter.mpr ⟨zh,hc⟩⟩))
  have iso := (biclique_row G xf yf dis shape).2.2 z (mem_sdiff.mpr ⟨zf,out⟩)
  have all := frame.2.2.1 z zf
  rw [iso,union_empty] at all
  change mask G C z=N z at all
  have sub : N z⊆C := all ▸ (inter_subset_right : mask G C z⊆C)
  have eight : (N z).card=8 := (G.card_neighborFinset_eq_degree _).trans (full z zf)
  have go (S R : Finset V) (join : R∪S=C) (m : h∈S) (sc : S.card=6) (ds : Disjoint R S)
      (ir : Independent G R) (is' : Independent G S) : False :=
    exceptional_outside_eight G cc sc m join is' (side_volume G join ds ir is' edges).ge
      asub bsub sep miss ia ib ha hb sub eight (free z) zh
  rcases mem_union.mp (split.symm ▸ hc) with m|m
  · exact go U D ((union_comm D U).trans split) m uc apart.symm id iu
  · exact go D U split m dc apart iu id

#print axioms adjacent_sevens_six_full_empty_central_row_86

/-- A central vertex missing every residual vertex is a twin of the
opposite root in any maximal triangle-free graph. -/
theorem central_root_twin_of_empty_row (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (u v h : V) (hc : h∈(G.neighborFinset u∪G.neighborFinset v)\{u,v})
    (clear : G.neighborFinset h∩(G.neighborFinset u∪G.neighborFinset v)ᶜ=∅) :
    G.neighborFinset h=G.neighborFinset u ∨ G.neighborFinset h=G.neighborFinset v := by
  classical
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  change G.neighborFinset h∩F=∅ at clear
  have incl : G.neighborFinset h⊆G.neighborFinset u∪G.neighborFinset v := by
    intro j jm
    by_contra nj
    have m : j∈G.neighborFinset h∩F := mem_inter.mpr ⟨jm,mem_compl.mpr nj⟩
    simp [clear] at m
  have go (r l : V) (hr : h∈G.neighborFinset r) (all : G.neighborFinset h⊆G.neighborFinset r∪G.neighborFinset l) :
      G.neighborFinset h=G.neighborFinset l :=
    neighborhood_antichain G sat (fun j jm => (mem_union.mp (all jm)).resolve_left (fun jr =>
      neighbor_independent G sat.prop r h j hr jr ((G.mem_neighborFinset _ _).mp jm)))
  rcases mem_union.mp (mem_sdiff.mp hc).1 with m|m
  · exact Or.inr (go u v m incl)
  · exact Or.inl (go v u m (by rwa [union_comm]))

#print axioms central_root_twin_of_empty_row

-- Every edge between two cells avoids pairs inside the independent set.
private theorem cell_capacity (P Q T : Finset V) (it : Independent G T) :
    (∑ i∈P,(mask G Q i).card)+(P∩T).card*(Q∩T).card≤P.card*Q.card := by
  classical
  have sub (i) (im : i∈P∩T) : mask G Q i⊆Q\(Q∩T) := fun j jm =>
    mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun m => it i (mem_inter.mp im).2 j (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have s := sum_le_sum (s:=P∩T) (fun i im => card_le_card (sub i im))
  have r := sum_le_sum (s:=P\(P∩T)) (fun (i : V) _ => card_le_card (show mask G Q i⊆Q from inter_subset_right))
  have add := sum_union (f:=fun i => (mask G Q i).card) (show Disjoint (P\(P∩T)) (P∩T) from sdiff_disjoint)
  rw [sdiff_union_of_subset inter_subset_left] at add
  simp only [sum_const,Nat.nsmul_eq_mul] at r s
  have p := card_sdiff_add_card_eq_card (show P∩T⊆P from inter_subset_left)
  have q := card_sdiff_add_card_eq_card (show Q∩T⊆Q from inter_subset_left)
  calc
    _ ≤ (P\(P∩T)).card*Q.card + (P∩T).card*(Q\(Q∩T)).card + (P∩T).card*(Q∩T).card := by omega
    _ = P.card*Q.card := by rw [Nat.add_assoc,←Nat.mul_add,q,←Nat.add_mul,p]

private theorem cell_deficit (P Q T : Finset V) (base : ℕ) (it : Independent G T)
    (spare : (∑ i∈P∩T,(8-G.degree i))≤1)
    (row : ∀ i∈P,G.degree i≤base+(mask G Q i).card) :
    (P∩T).card*(8-(base+(Q.card-(Q∩T).card)))≤1 := by
  classical
  have each (i) (im : i∈P∩T) : 8-(base+(Q.card-(Q∩T).card))≤8-G.degree i := by
    have sub : mask G Q i⊆Q\(Q∩T) := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun m =>
      it i (mem_inter.mp im).2 j (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    have upper := card_le_card sub
    rw [card_sdiff_of_subset inter_subset_left] at upper
    have d := row i (mem_inter.mp im).1
    omega
  have b := (sum_le_sum (s:=P∩T) each).trans spare
  simpa only [sum_const,Nat.nsmul_eq_mul] using b

-- Any independent eight-set disjoint from h misses the unique A vertex
-- on the root side of h. Only the four cell sizes and their intersections
-- with the eight-set enter this calculation.
private theorem isolate_profile {A B C S R T : Finset V} {h : V}
    (asub : A⊆C) (bsub : B⊆C) (sep : Disjoint A B) (miss : C\(A∪B)={h})
    (ac : A.card=5) (bc : B.card=6) (ia : Independent G A) (ib : Independent G B)
    (split : R∪S=C) (apart : Disjoint R S) (sc : S.card=6) (rc : R.card=6)
    (is' : Independent G S) (ir : Independent G R) (hs : h∈S)
    (count : 15≤∑ i∈S,(mask G R i).card)
    (ha : 2≤(mask G A h).card) (hb : 2≤(mask G B h).card)
    (degreeA : ∀ i∈A,G.degree i≤6+(mask G C i).card)
    (degreeB : ∀ i∈B,G.degree i≤7+(mask G C i).card)
    (spare : ∀ P⊆A∪B,(∑ i∈P,(8-G.degree i))≤1)
    (ts : T⊆A∪B) (tc : T.card=8) (it : Independent G T) :
    (A∩S).card=1 ∧ (B∩R).card=2 ∧ ((A∩S)∩T).card=0 ∧ (∑ i∈S,(mask G R i).card)≤15 := by
  classical
  let AL := A∩S
  let AR := A∩R
  let BL := B∩S
  let BR := B∩R
  have tri (x) (m : x∈C) : x∈A ∨ x∈B ∨ x=h := by
    by_cases ab : x∈A∪B
    · exact (mem_union.mp ab).imp_right Or.inl
    · exact Or.inr (Or.inr (mem_singleton.mp (miss ▸ mem_sdiff.mpr ⟨m,ab⟩)))
  have off : h∉A∪B := (mem_sdiff.mp (show h∈C\(A∪B) from miss.symm ▸ mem_singleton_self h)).2
  have apartA : Disjoint AL AR := apart.symm.mono inter_subset_right inter_subset_right
  have apartB : Disjoint BL BR := apart.symm.mono inter_subset_right inter_subset_right
  have halves (K : Finset V) (sub : K⊆C) : (K∩S)∪(K∩R)=K := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun m => m.elim And.left And.left, fun m => ((mem_union.mp (split.symm ▸ sub m)).symm).imp (And.intro m) (And.intro m)⟩
  have apartL : Disjoint AL BL := sep.mono inter_subset_left inter_subset_left
  have apartR : Disjoint AR BR := sep.mono inter_subset_left inter_subset_left
  have hOff : h∉AL∪BL := fun m => off ((mem_union.mp m).elim (fun l => mem_union_left _ (mem_inter.mp l).1) (fun r => mem_union_right _ (mem_inter.mp r).1))
  have left : insert h (AL∪BL)=S := by
    ext x
    constructor
    · intro m
      exact (mem_insert.mp m).elim (fun e => e ▸ hs) (fun ab => (mem_union.mp ab).elim (fun a => (mem_inter.mp a).2) (fun b => (mem_inter.mp b).2))
    · intro m
      rcases tri x (split ▸ mem_union_right R m) with a|b|e
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨a,m⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨b,m⟩))
      · exact mem_insert.mpr (Or.inl e)
  have right : AR∪BR=R := by
    apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
    intro x m
    rcases tri x (split ▸ mem_union_left S m) with a|b|e
    · exact mem_union_left _ (mem_inter.mpr ⟨a,m⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨b,m⟩)
    · exact False.elim (disjoint_left.mp apart m (e ▸ hs))
  have ca := card_union_of_disjoint apartA
  have cb := card_union_of_disjoint apartB
  rw [show AL∪AR=A from halves A asub,ac] at ca
  rw [show BL∪BR=B from halves B bsub,bc] at cb
  have cs := congrArg Finset.card left
  rw [card_insert_of_notMem hOff,card_union_of_disjoint apartL,sc] at cs
  have coords : AR.card=5-AL.card ∧ BL.card=5-AL.card ∧ BR.card=1+AL.card := by omega
  have nei (K : Finset V) (sub : K⊆C) : mask G K h⊆K∩R := fun j jm =>
    mem_inter.mpr ⟨(mem_inter.mp jm).2,(mem_union.mp (split.symm ▸ sub (mem_inter.mp jm).2)).resolve_right
      (fun js => is' h hs j js ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))⟩
  have highA : 2≤AR.card := ha.trans (card_le_card (nei A asub))
  have highB : 2≤BR.card := hb.trans (card_le_card (nei B bsub))
  have oneSide (K O : Finset V) (ik : Independent G K) (dec : ∀ j∈C,j∈K ∨ j∈O ∨ j=h)
      (i) (im : i∈K∩S) : mask G C i⊆mask G (O∩R) i := by
    intro j jm
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have r := (mem_union.mp (split.symm ▸ (mem_inter.mp jm).2)).resolve_right (fun s => is' i (mem_inter.mp im).2 j s e)
    have o := ((dec j (mem_inter.mp jm).2).resolve_left (fun k => ik i (mem_inter.mp im).1 j k e)).resolve_right
      (fun q => disjoint_left.mp apart r (q ▸ hs))
    exact mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_inter.mpr ⟨o,r⟩⟩
  have rev (i) (m : i∈C) : i∈B ∨ i∈A ∨ i=h := by rcases tri i m with t|t|t; exact Or.inr (Or.inl t); exact Or.inl t; exact Or.inr (Or.inr t)
  have al := oneSide A B ia tri
  have bl := oneSide B A ib rev
  have ar (i) (im : i∈AR) : mask G C i⊆insert h (mask G BL i) := by
    intro j jm
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    have s := (mem_union.mp (split.symm ▸ (mem_inter.mp jm).2)).resolve_left (fun r => ir i (mem_inter.mp im).2 j r e)
    rcases (tri j (mem_inter.mp jm).2).resolve_left (fun a => ia i (mem_inter.mp im).1 j a e) with b|eq
    · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_inter.mpr ⟨b,s⟩⟩)
    · exact mem_insert.mpr (Or.inl eq)
  have liftR (i) : mask G R i⊆mask G C i := fun j jm => mem_inter.mpr ⟨(mem_inter.mp jm).1,split ▸ mem_union_left S (mem_inter.mp jm).2⟩
  have lossA := sum_le_sum (s:=AL) fun i im => card_le_card ((liftR i).trans (al i im))
  have lossB := sum_le_sum (s:=BL) fun i im => card_le_card ((liftR i).trans (bl i im))
  have tally : (∑ i∈S,(mask G R i).card)=(mask G R h).card+
      ((∑ i∈AL,(mask G R i).card)+(∑ i∈BL,(mask G R i).card)) := by
    rw [←left,sum_insert hOff,sum_union apartL]
  have side := count
  rw [tally] at side
  have hcap : (mask G R h).card≤6 := (card_le_card (show mask G R h⊆R from inter_subset_right)).trans_eq rc
  have aCap := cell_capacity G AL BR T it
  have bCap := cell_capacity G BL AR T it
  change (∑ i∈AL,(mask G R i).card)≤∑ i∈AL,(mask G BR i).card at lossA
  change (∑ i∈BL,(mask G R i).card)≤∑ i∈BL,(mask G AR i).card at lossB
  have budget : 9+(AL∩T).card*(BR∩T).card+(BL∩T).card*(AR∩T).card≤AL.card*BR.card+BL.card*AR.card := by omega
  have dAL := cell_deficit G AL BR T 6 it (spare _ (inter_subset_left.trans (inter_subset_left.trans subset_union_left))) (fun i im =>
    (degreeA i (mem_inter.mp im).1).trans (Nat.add_le_add_left (card_le_card (al i im)) _))
  have dBL := cell_deficit G BL AR T 7 it (spare _ (inter_subset_left.trans (inter_subset_left.trans subset_union_right))) (fun i im =>
    (degreeB i (mem_inter.mp im).1).trans (Nat.add_le_add_left (card_le_card (bl i im)) _))
  have dAR := cell_deficit G AR BL T 7 it (spare _ (inter_subset_left.trans (inter_subset_left.trans subset_union_left))) (fun i im => by
    have d := degreeA i (mem_inter.mp im).1
    have cap := (card_le_card (ar i im)).trans (card_insert_le ..)
    omega)
  have intersectCard (P Q : Finset V) (d : Disjoint P Q) :
      (P∩T).card+(Q∩T).card=((P∪Q)∩T).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]
  have totalA := intersectCard AL AR apartA
  have totalB := intersectCard BL BR apartB
  have together := intersectCard A B sep
  rw [show AL∪AR=A from halves A asub] at totalA
  rw [show BL∪BR=B from halves B bsub] at totalB
  rw [inter_eq_right.mpr ts,tc] at together
  have capT (P : Finset V) : (P∩T).card≤P.card := card_le_card inter_subset_left
  have a := capT AL; have b := capT AR; have c := capT BL; have d := capT BR
  rw [coords.1,coords.2.1,coords.2.2] at budget
  rw [coords.2.2] at dAL
  rw [coords.2.1] at dAR
  rw [coords.1] at dBL
  obtain ⟨p,i,ceil⟩ := only_profile AL.card (AL∩T).card (AR∩T).card (BL∩T).card (BR∩T).card
    (by omega) (by omega) budget dAL dAR dBL (by omega)
  rw [coords.2.2] at aCap
  rw [coords.2.1,coords.1] at bCap
  change AL.card=1 ∧ BR.card=2 ∧ (AL∩T).card=0 ∧ (∑ v∈S,(mask G R v).card)≤15
  exact ⟨p,by omega,i,by omega⟩

open private central_row from FiveCenters

-- Central degrees are bounded by omitting the opposite residual twin class.
private theorem central_class_bounds {F C X Y A B : Finset V}
    (fc : F.card=8) (cf : Disjoint C F)
    (row : ∀ i∈C,1+(mask G C i).card+(mask G F i).card=G.degree i)
    (xf : X⊆F) (yf : Y⊆F) (xc : X.card=2) (yc : Y.card=3)
    (asub : A⊆C) (bsub : B⊆C) (sep : Disjoint A B)
    (tx : ∀ i∈X,G.neighborFinset i=A∪Y) (ty : ∀ i∈Y,G.neighborFinset i=B∪X) :
    (∀ i∈A,∀ j∈Y,¬G.Adj i j) ∧ (∀ i∈A,G.degree i≤6+(mask G C i).card) ∧
    (∀ i∈B,G.degree i≤7+(mask G C i).card) := by
  classical
  have avY (i) (im : i∈A) (j) (jm : j∈Y) : ¬G.Adj i j := by
    intro e
    have m : i∈G.neighborFinset j := (G.mem_neighborFinset _ _).mpr e.symm
    exact (mem_union.mp (ty j jm ▸ m)).elim (disjoint_left.mp sep im) (fun t => disjoint_left.mp cf (asub im) (xf t))
  have bvX (i) (im : i∈B) (j) (jm : j∈X) : ¬G.Adj i j := by
    intro e
    have m : i∈G.neighborFinset j := (G.mem_neighborFinset _ _).mpr e.symm
    exact (mem_union.mp (tx j jm ▸ m)).elim (fun t => disjoint_left.mp sep t im) (fun t => disjoint_left.mp cf (bsub im) (yf t))
  have capF {K : Finset V} {i : V} (sub : K⊆F) (off : ∀ j∈K,¬G.Adj i j) :
      (mask G F i).card≤8-K.card := by
    have inc : mask G F i⊆F\K := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun k => off j k ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    simpa only [card_sdiff_of_subset sub,fc] using card_le_card inc
  have degreeA (i) (im : i∈A) : G.degree i≤6+(mask G C i).card := by
    have r := row i (asub im)
    have f := capF yf (avY i im)
    rw [yc] at f
    omega
  have degreeB (i) (im : i∈B) : G.degree i≤7+(mask G C i).card := by
    have r := row i (bsub im)
    have f := capF xf (bvX i im)
    rw [xc] at f
    omega
  exact ⟨avY,degreeA,degreeB⟩

/-- Every graph in the six-edge zero-deficit branch can be made bipartite
by deleting at most seventeen undirected edges. -/
theorem adjacent_sevens_six_full_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨X,xf,Y,yf,dis,xc,yc,ic,shape⟩ := adjacent_sevens_six_full_biclique_86 G ht order mass cap uv du dv bad size df
  let A := X.biUnion (fun i => G.neighborFinset i∩C)
  let B := Y.biUnion (fun i => G.neighborFinset i∩C)
  let I := F\(X∪Y)
  obtain ⟨ac,bc,sep,tx,ty,h,miss,ha,hb⟩ := adjacent_sevens_six_full_twin_classes_86 G ht order mass cap uv du dv bad size df X xf Y yf dis xc yc ic shape
  change C\(A∪B)={h} at miss
  have hc := (mem_sdiff.mp (show h∈C\(A∪B) from miss.symm ▸ mem_singleton_self h)).1
  obtain ⟨q,qc,clear⟩ := adjacent_sevens_six_full_empty_central_row_86 G ht order mass cap uv du dv bad size df
  change mask G F q=∅ at clear
  have notNeighbor (i) (im : i∈F) : q∉G.neighborFinset i := by
    intro m
    have e : i∈mask G F q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm,im⟩
    simp [clear] at e
  have absent (K : Finset V) (kf : K⊆F) : q∉K.biUnion (fun i => G.neighborFinset i∩C) := by
    intro m
    obtain ⟨i,im,e⟩ := mem_biUnion.mp m
    exact notNeighbor i (kf im) (mem_inter.mp e).1
  have eq : q=h := mem_singleton.mp (miss ▸ mem_sdiff.mpr ⟨qc,fun m => (mem_union.mp m).elim (absent X xf) (absent Y yf)⟩)
  subst q
  let N (i : V) := G.neighborFinset i
  change ∀ j∈X,N j=A∪Y at tx
  change ∀ j∈Y,N j=B∪X at ty
  have asub : A⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  have bsub : B⊆C := fun i im => by obtain ⟨j,_,m⟩ := mem_biUnion.mp im; exact (mem_inter.mp m).2
  have free (j) : Independent G (N j) := fun x xm y ym => neighbor_independent G ht j x y xm ym
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have ia : Independent G A := fun j jm k km => free x j ((tx x xm).symm ▸ mem_union_left _ jm) k ((tx x xm).symm ▸ mem_union_left _ km)
  have ib : Independent G B := fun j jm k km => free y j ((ty y ym).symm ▸ mem_union_left _ jm) k ((ty y ym).symm ▸ mem_union_left _ km)
  have full (i) (im : i∈F) : G.degree i=8 := by have := (sum_eq_zero_iff.mp df) i im; have := cap i; omega
  have frame := residual_edge_frame G ht order cap uv du dv
  have fc : F.card=8 := frame.1
  have row := central_row G ht uv
  change ∀ i∈C,1+(mask G C i).card+(mask G F i).card=G.degree i at row
  have cf : Disjoint C F := disjoint_compl_right.mono_left sdiff_subset
  obtain ⟨avY,degreeA,degreeB⟩ := central_class_bounds G fc cf row xf yf xc yc asub bsub sep tx ty
  have iso := (biclique_row G xf yf dis shape).2.2
  have isolated (z) (zm : z∈I) : N z⊆A∪B := by
    have all := frame.2.2.1 z (mem_sdiff.mp zm).1
    rw [iso z zm,union_empty] at all
    change mask G C z=N z at all
    intro j jm
    have jc := (mem_inter.mp (all.symm ▸ jm : j∈mask G C z)).2
    by_contra outside
    have e : j=h := mem_singleton.mp (miss ▸ mem_sdiff.mpr ⟨jc,outside⟩)
    exact notNeighbor z (mem_sdiff.mp zm).1 (e ▸ jm)
  have eight (z) (zm : z∈I) : (N z).card=8 := (G.card_neighborFinset_eq_degree _).trans (full z (mem_sdiff.mp zm).1)
  have edges := central_fifteen G ht order mass cap uv du dv size full
  let deficit (i : V) := 8-G.degree i
  have tot : (∑ i,deficit i)=4 := by
    have sums := sum_congr (s₁:=(univ : Finset V)) rfl (fun i _ => Nat.sub_add_cancel (cap i))
    change (∑ i,(deficit i+G.degree i))=∑ _i : V,8 at sums
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at sums
    omega
  let U := (N u).erase v
  let D := (N v).erase u
  obtain ⟨split,apart,uc,dc,iu,id⟩ := root_sides G ht uv du dv
  change U∪D=C at split
  have finish (R S : Finset V) (join : R∪S=C) (ds : Disjoint R S) (rc : R.card=6) (sc : S.card=6)
      (ir : Independent G R) (is' : Independent G S) (hs : h∈S) : False := by
    have opp (i) (im : i∈S) : mask G C i⊆R := fun j jm => (mem_union.mp (join.symm ▸ (mem_inter.mp jm).2)).resolve_right
      (fun m => is' i im j m ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
    have hh := row h hc
    rw [clear,card_empty] at hh
    have bound := (card_le_card (opp h hs)).trans_eq rc
    have dh : 1≤deficit h := by dsimp [deficit]; omega
    have outside := (mem_sdiff.mp (show h∈C\(A∪B) from miss.symm ▸ mem_singleton_self h)).2
    have roots : h∉({u,v}:Finset V) := (mem_sdiff.mp hc).2
    have spare (P : Finset V) (sub : P⊆A∪B) : (∑ i∈P,deficit i)≤1 := by
      let E := insert h ({u,v}:Finset V)
      have pe : Disjoint P E := disjoint_left.mpr fun i im e =>
        (mem_insert.mp e).elim (fun eq => outside (eq ▸ sub im))
          (fun rm => (mem_sdiff.mp ((union_subset asub bsub) (sub im))).2 rm)
      have audit := sum_le_sum_of_subset (f:=deficit) (subset_univ (P∪E))
      rw [sum_union pe,tot] at audit
      change (∑ i∈P,deficit i)+(∑ i∈insert h ({u,v}:Finset V),deficit i)≤4 at audit
      rw [sum_insert roots,sum_pair uv.ne,show deficit u=1 by simp [deficit,du],show deficit v=1 by simp [deficit,dv]] at audit
      omega
    have count := side_volume G join ds ir is' edges
    have prof (z) (zm : z∈I) := isolate_profile G asub bsub sep miss ac bc ia ib join ds sc rc is' ir hs count.ge ha hb
      degreeA degreeB spare (isolated z zm) (eight z zm) (free z)
    obtain ⟨z,zm⟩ := card_pos.mp (show 0<I.card by change I.card=3 at ic; omega)
    obtain ⟨one,two,_⟩ := prof z zm
    obtain ⟨w,wm⟩ := card_pos.mp (show 0<(A∩S).card by omega)
    have wa := (mem_inter.mp wm).1
    have ws := (mem_inter.mp wm).2
    have fsub : mask G F w⊆X := by
      intro i im
      by_contra nx
      have wi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      have ny := fun m => avY w wa i m wi
      have imI : i∈I := mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun m => (mem_union.mp m).elim nx ny⟩
      have zero := (prof i imI).2.2.1
      have it : w∈(A∩S)∩N i := mem_inter.mpr ⟨wm,(G.mem_neighborFinset _ _).mpr wi.symm⟩
      exact (notMem_empty w) (card_eq_zero.mp zero ▸ it)
    have csub : mask G C w⊆B∩R := by
      intro j jm
      have r := opp w ws jm
      have eq : j≠h := fun e => disjoint_left.mp ds r (e ▸ hs)
      have ab : j∈A∪B := by
        by_contra no
        exact eq (mem_singleton.mp (miss ▸ mem_sdiff.mpr ⟨(mem_inter.mp jm).2,no⟩))
      exact mem_inter.mpr ⟨(mem_union.mp ab).resolve_left (fun a => ia w wa j a ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)),r⟩
    have dfw := spare {w} (singleton_subset_iff.mpr (mem_union_left B wa))
    rw [sum_singleton] at dfw
    change 8-G.degree w≤1 at dfw
    have f := card_le_card fsub
    have c := card_le_card csub
    have d := row w (asub wa)
    omega
  rcases mem_union.mp (split.symm ▸ hc) with hm|hm
  · exact finish D U ((union_comm D U).trans split) apart.symm dc uc id iu hm
  · exact finish U D split apart uc dc iu id hm

#print axioms adjacent_sevens_six_full_cut_86

/-- For a maximal obstruction with six residual edges, the residual degree
deficit is exactly one. -/
theorem adjacent_sevens_six_exact_deficit_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=1 := by
  classical
  intro F size
  have small := adjacent_sevens_six_deficit_left_86 G sat order mass cap uv du dv bad size
  change (∑ i∈F,(8-G.degree i))≤1 at small
  by_contra ne
  have zero : (∑ i∈F,(8-G.degree i))=0 := by omega
  exact bad (adjacent_sevens_six_full_cut_86 G sat.prop order mass cap uv du dv size zero)

#print axioms adjacent_sevens_six_exact_deficit_86
-- At total deficit one there is a unique seven and every other degree is eight.
private theorem locate_one (S : Finset V) (cap : ∀ i,G.degree i≤8)
    (one : (∑ i∈S,(8-G.degree i))=1) :
    ∃ i∈S,G.degree i=7 ∧ ∀ j∈S,j≠i → G.degree j=8 := by
  classical
  obtain ⟨i,im,positive⟩ : ∃ i∈S,0<8-G.degree i := by
    by_contra! no
    have z := sum_eq_zero (s:=S) (f:=fun i => 8-G.degree i) (fun j jm => Nat.eq_zero_of_le_zero (no j jm))
    omega
  have lo := single_le_sum (s:=S) (f:=fun i => 8-G.degree i) (fun _ _ => Nat.zero_le _) im
  refine ⟨i,im,by omega,?_⟩
  intro j jm ne
  have pair := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (insert_subset jm (singleton_subset_iff.mpr im))
  rw [sum_pair ne,one] at pair
  have := cap j
  omega

/-- A surviving six-edge residual has one seven in each of the residual
and central sets, with every other degree there eight. The central set
induces exactly sixteen edges. -/
theorem adjacent_sevens_six_degree_profile_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 →
    (G.induce (C:Set V)).edgeFinset.card=16 ∧
    (∃ i∈F,G.degree i=7 ∧ ∀ j∈F,j≠i → G.degree j=8) ∧
    (∃ i∈C,G.degree i=7 ∧ ∀ j∈C,j≠i → G.degree j=8) := by
  classical
  intro F C size
  let R : Finset V := {u,v}
  let X := G.neighborFinset u∪G.neighborFinset v
  let D (i : V) := 8-G.degree i
  have df : (∑ x∈F,D x)=1 := adjacent_sevens_six_exact_deficit_86 G sat order mass cap uv du dv bad size
  have wr : R⊆X := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have whole : R∪C=X := union_sdiff_of_subset wr
  have rC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have digits (S : Finset V) : (∑ i∈S,D i)+(∑ i∈S,G.degree i)=S.card*8 := by
    have t := sum_congr (s₁:=S) rfl (fun i _ => show D i+G.degree i=8 from Nat.sub_add_cancel (cap i))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using t
  have total := digits univ
  rw [card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at total
  have split := sum_add_sum_compl X D
  change (∑ x∈X,D x)+(∑ x∈F,D x)=_ at split
  rw [←whole,sum_union rC,df,show (∑ x∈R,D x)=2 by
    change (∑ x∈({u,v}:Finset V),D x)=2; rw [sum_pair uv.ne]; simp [D,du,dv]] at split
  have dc : (∑ x∈C,D x)=1 := by omega
  refine ⟨?_,locate_one G F cap df,locate_one G C cap dc⟩
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have c := digits C
  rw [dc,show C.card=12 from frame.2.1] at c
  have rows := sum_congr (s₁:=F) rfl (fun i im => frame.2.2.2.1 i im)
  change (∑ i∈F,((mask G C i).card+((mask G F i).card+D i)))=∑ _i∈F,8 at rows
  have vf := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vf
  rw [sum_add_distrib,sum_add_distrib,df,vf,size,sum_const,show F.card=8 from frame.1,Nat.nsmul_eq_mul] at rows
  have scan := sum_congr (s₁:=C) rfl (fun i im => central_row G sat.prop uv i im)
  change (∑ i∈C,(1+(mask G C i).card+(mask G F i).card))=∑ i∈C,G.degree i at scan
  have vc := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vc
  rw [sum_add_distrib,sum_add_distrib,sum_const,show C.card=12 from frame.2.1,Nat.nsmul_eq_mul,vc] at scan
  have cross := internal_sum G C F
  omega

#print axioms adjacent_sevens_six_degree_profile_86
end Erdos23AdjacentNine
