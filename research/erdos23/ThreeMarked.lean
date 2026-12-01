import FourMarked

/-! A degree-three residual center next to a full leaf, and the
three-edge graph remaining after deletion of the marked seven. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint mask_add Independent independent_zero residual_edge_frame neighbor_independent from AdjacentNine
open private root_profile move_pair from FourMarked
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

set_option maxHeartbeats 1000000 in
/-- A full residual three-valent center with a full leaf and a full
residual isolate yields a seventeen-edge cut. -/
theorem adjacent_sevens_six_full_leaf_isolate_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∀ t∈F,G.degree t=8 → (G.neighborFinset t∩F).card=3 →
    ∀ h∈F,G.degree h=8 → G.neighborFinset h∩F={t} →
    ∀ z∈F,G.degree z=8 → G.neighborFinset z∩F=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size t tf dt three h hf dh leaf z zf dz jz
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
  let W := mask G C
  obtain ⟨edges,⟨q,qf,dq,reg⟩,w,_,dw,creg⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  obtain ⟨q',qf',dq',_,_,poss⟩ := adjacent_sevens_six_two_or_three_marked_86 G sat order mass cap uv du dv bad size
  have same : q'=q := by by_contra ne; have := reg q' qf' ne; omega
  subst q'
  have qdeg : 2≤(J q).card := poss.elim (fun h => h.1.ge) (fun h => h.1 ▸ (by decide : 2≤3))
  have tq : t≠q := fun e => by rw [e,dq] at dt; contradiction
  change (J t).card=3 at three
  change J h={t} at leaf
  change J z=∅ at jz
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change C.card=12 at cc
  change F.card=8 at fc
  have widths (i) (im : i∈F) : (W i).card+(J i).card=G.degree i := by
    have h := row i im
    change (W i).card+((J i).card+(8-G.degree i))=8 at h
    have := cap i; omega
  have free (P : Finset V) (i : V) : Independent G (mask G P i) := fun x xm y ym =>
    neighbor_independent G sat.prop i x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have edge {P : Finset V} {i j : V} (m : j∈mask G P i) : G.Adj i j := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have hit {P : Finset V} {i j : V} (e : G.Adj i j) (jm : j∈P) : j∈mask G P i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩
  let A := W t
  let B := C\A
  have asub : A⊆C := inter_subset_right
  have bs : B⊆C := sdiff_subset
  have join : A∪B=C := union_sdiff_of_subset asub
  have sep : Disjoint A B := sdiff_disjoint.symm
  have ia : Independent G A := free C t
  have th := (edge (show t∈J h from leaf.symm ▸ mem_singleton_self _)).symm
  have ac : A.card=5 := by change (W t).card=5; have := widths t tf; omega
  have bc : B.card=7 := by rw [show B=C\A from rfl,card_sdiff_of_subset asub,cc,ac]
  have wh : W h=B := by
    apply eq_of_subset_of_card_le (fun i m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,fun a =>
      disjoint_left.mp (mask_disjoint G sat.prop C th) a m⟩)
    change B.card≤(W h).card
    have width := widths h hf
    rw [leaf,card_singleton] at width
    omega
  have ib : Independent G B := wh ▸ free C h
  have Tn : W z=G.neighborFinset z := by have p := parts z zf; change W z∪J z=_ at p; simpa [jz] using p
  have tc : (W z).card=8 := by rw [Tn,G.card_neighborFinset_eq_degree,dz]
  have dist := (root_profile G sat.prop uv du dv A B join sep ia ib (Or.inl ac) edges z tc).1 ac
  -- If the isolate sees all five vertices of A, its three neighbors in B
  -- have empty central rows and miss at least two residual vertices.
  have less : (mask G A z).card≠5 := by
    intro eq
    have allA : mask G A z=A := eq_of_subset_of_card_le inter_subset_right (by omega)
    have an : A⊆G.neighborFinset z := fun _ m => (mem_inter.mp (allA.symm ▸ m : _∈mask G A z)).1
    have tally := mask_add G z A B sep
    rw [join] at tally
    change (W z).card=(mask G A z).card+(mask G B z).card at tally
    obtain ⟨i,im,iw⟩ := exists_mem_ne (s:=mask G B z) (by omega) w
    have bi := (mem_inter.mp im).2
    have ic := bs bi
    have ci : W i=∅ := eq_empty_iff_forall_notMem.mpr fun j jm => by
      have ab := mem_union.mp (join.symm ▸ (mem_inter.mp jm).2)
      exact ab.elim (fun am => neighbor_independent G sat.prop z i j (mem_inter.mp im).1 (an am) (edge jm)) (fun bm => ib i bi j bm (edge jm))
    have nt : t∉J i := fun m => (mem_sdiff.mp bi).2 (hit (edge m).symm ic)
    obtain ⟨j,jm,jt⟩ := exists_mem_ne (s:=J q) (by omega) t
    have qj := edge jm
    have omitted : ∃ k∈F,k≠t ∧ k∉J i := by
      by_cases m : q∈J i
      · exact ⟨j,(mem_inter.mp jm).2,jt,fun n => neighbor_independent G sat.prop i q j (mem_inter.mp m).1 (mem_inter.mp n).1 qj⟩
      · exact ⟨q,qf,tq.symm,m⟩
    obtain ⟨k,kf,kt',km⟩ := omitted
    have low := card_le_card (show J i⊆(F.erase t).erase k from fun j m => mem_erase.mpr
      ⟨fun e => km (e ▸ m),mem_erase.mpr ⟨fun e => nt (e ▸ m),(mem_inter.mp m).2⟩⟩)
    rw [card_erase_of_mem (mem_erase.mpr ⟨kt',kf⟩),card_erase_of_mem tf,fc] at low
    have cent := central_row G sat.prop uv i ic
    change 1+(W i).card+(J i).card=G.degree i at cent
    rw [ci,card_empty,creg i ic iw] at cent
    omega
  let S := G.neighborFinset t
  have iS : Independent G S := fun i im j jm => neighbor_independent G sat.prop t i j im jm
  have sc : S.card=8 := (G.card_neighborFinset_eq_degree t).trans dt
  have partS : A∪J t=S := parts t tf
  have ds' (i) (im : i∈S) : 8≤G.degree i+(if i=q then 1 else 0)+(if i=w then 1 else 0) := by
    rcases mem_union.mp (partS.symm ▸ im) with m|m
    · by_cases eq : i=w
      · subst i; simp [dw]
      · rw [creg i (asub m) eq]; omega
    · by_cases eq : i=q
      · subst i; simp [dq]
      · rw [reg i (mem_inter.mp m).2 eq]; omega
  have volume := sum_le_sum (s:=S) ds'
  have one (x : V) : (∑ i∈S,if i=x then (1:ℕ) else 0)≤1 := by by_cases m : x∈S <;> simp [m]
  rw [sum_const,Nat.nsmul_eq_mul,sc,sum_add_distrib,sum_add_distrib] at volume
  have bound : 62≤∑ i∈S,G.degree i := by have := one q; have := one w; omega
  have nz : z∉S := fun m => (notMem_empty t) (jz ▸ (hit ((G.mem_neighborFinset _ _).mp m).symm tf : t∈J z))
  have zrow : mask G S z=mask G A z := by
    apply Subset.antisymm _ (fun i m => hit (edge m) (partS ▸ mem_union_left _ (mem_inter.mp m).2))
    intro i m
    rcases mem_union.mp (partS.symm ▸ (mem_inter.mp m).2) with a|j
    · exact hit (edge m) a
    · exact False.elim ((notMem_empty i) (jz ▸ hit (edge m) (mem_inter.mp j).2))
  have choose (r : V) (dr : G.degree r=7) (offF : ∀ i∈F,¬G.Adj r i)
      (cheap : (mask G A r).card=0 ∨ ((mask G A r).card=1 ∧ (mask G A z).card≤2)) : False := by
    have rs : r∉S := fun m => offF t tf ((G.mem_neighborFinset _ _).mp m).symm
    have eq : mask G S r=mask G A r := by
      apply Subset.antisymm _ (fun i m => hit (edge m) (partS ▸ mem_union_left _ (mem_inter.mp m).2))
      intro i m
      rcases mem_union.mp (partS.symm ▸ (mem_inter.mp m).2) with a|j
      · exact hit (edge m) a
      · exact False.elim (offF i (mem_inter.mp j).2 (edge m))
    exact bad (move_pair G mass iS bound rs nz (by intro e; rw [e,dz] at dr; contradiction) (offF z zf) dr dz
      (by rw [eq,zrow]; omega))
  have uoff (i) (im : i∈F) (e : G.Adj u i) := mem_compl.mp im (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e))
  have voff (i) (im : i∈F) (e : G.Adj v i) := mem_compl.mp im (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e))
  by_cases le : (mask G A u).card≤(mask G A v).card
  · exact choose u du uoff (by rw [min_eq_left le] at dist; omega)
  · exact choose v dv voff (by rw [min_eq_right (by omega : (mask G A v).card≤(mask G A u).card)] at dist; omega)

#print axioms adjacent_sevens_six_full_leaf_isolate_cut_86

open private remove_vertex_volume from SixHub
open private FiveHighParts.induced_volume star_of_no_matching from AdjacentNine

-- On deleting q, both ends of a surviving edge have full ambient degree.
-- Their combined residual degree falls by at most one, as a triangle is forbidden.
private theorem erase_pair_bound (ht : G.CliqueFree 3) (F : Finset V) (q : V) (qf : q∈F)
    (slot : ∀ i∈F.erase q,∀ j∈F.erase q,G.Adj i j → 4≤(mask G F i).card+(mask G F j).card) :
    let K := F.erase q
    let d := fun i => (mask G K i).card
    ∀ i∈K,∀ j∈K,G.Adj i j →
      3≤d i+d j ∧ (d i+d j=3 → G.Adj q i ∨ G.Adj q j) := by
  classical
  intro K d i im j jm ij
  have cut (x) : (mask G F x).card=d x+(if G.Adj q x then 1 else 0) := by
    have k := mask_add G x K {q} (disjoint_singleton_right.mpr (notMem_erase q F))
    have join : K∪{q}=F := by ext y; simp [K]; grind
    rw [join] at k
    by_cases e : G.Adj q x
    · have hit : mask G {q} x={q} := inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr e.symm))
      rw [hit,card_singleton] at k
      simpa only [if_pos e] using k
    · have zero : mask G {q} x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
        e (mem_singleton.mp (mem_inter.mp ym).2 ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm)
      rw [zero,card_empty] at k
      simpa only [if_neg e] using k
  have k := slot i im j jm ij
  rw [cut i,cut j] at k
  have no (h : G.Adj q i) (g : G.Adj q j) := neighbor_independent G ht q i j
    ((G.mem_neighborFinset _ _).mpr h) ((G.mem_neighborFinset _ _).mpr g) ij
  by_cases h : G.Adj q i <;> by_cases g : G.Adj q j
  · exact (no h g).elim
  · rw [if_pos h,if_neg g] at k
    exact ⟨by omega,fun _ => Or.inl h⟩
  · rw [if_neg h,if_pos g] at k
    exact ⟨by omega,fun _ => Or.inr g⟩
  · rw [if_neg h,if_neg g] at k
    exact ⟨by omega,fun eq => by omega⟩

set_option maxHeartbeats 1200000 in
/-- Two disjoint edges after deleting the marked residual three-valent
vertex suffice to color the entire graph with at most seventeen losses. -/
theorem adjacent_sevens_six_three_matching_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (G.neighborFinset q∩F).card=3 →
    let K := F.erase q
    ∀ a∈K,∀ b∈K,∀ c∈K,∀ d∈K,G.Adj a b → G.Adj c d → Disjoint ({a,b}:Finset V) {c,d} →
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F size q qf dq three K a ak b bk c ck d dk ab cd dis
  by_contra bad
  let J := mask G F
  let D := mask G K
  let P : Finset V := {a,b}
  let Q : Finset V := {c,d}
  let H := P∪Q
  have pk : P⊆K := insert_subset ak (singleton_subset_iff.mpr bk)
  have sk : Q⊆K := insert_subset ck (singleton_subset_iff.mpr dk)
  have hk : H⊆K := union_subset pk sk
  have part : Disjoint P Q := dis
  obtain ⟨_,⟨r,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=r := by by_contra ne; have := reg q qf ne; omega
  subst r
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have fc : F.card=8 := frame.1
  have kc : K.card=7 := by change (F.erase q).card=7; rw [card_erase_of_mem qf,fc]
  have deg (i) (im : i∈K) := reg i (mem_erase.mp im).2 (mem_erase.mp im).1
  have slot (i) (im : i∈K) (j) (jm : j∈K) (ij : G.Adj i j) : 4≤(J i).card+(J j).card := by
    have bound := frame.2.2.2.2 i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij
    change 4≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) at bound
    rw [deg i im,deg j jm] at bound
    omega
  have sums := erase_pair_bound G sat.prop F q qf slot
  have pab := sums a ak b bk ab
  have pcd := sums c ck d dk cd
  change 3≤(D a).card+(D b).card ∧ _ at pab
  change 3≤(D c).card+(D d).card ∧ _ at pcd
  have peel := remove_vertex_volume G F qf
  change (∑ i∈F,(J i).card)=(∑ i∈K,(D i).card)+2*(J q).card at peel
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  change (J q).card=3 at three
  rw [size] at vol
  have hsum : (∑ i∈H,(D i).card)=(D a).card+(D b).card+((D c).card+(D d).card) := by
    change (∑ i∈P∪Q,_)=_
    rw [sum_union part,show P={a,b} from rfl,show Q={c,d} from rfl,sum_pair ab.ne,sum_pair cd.ne]
  have total := sum_sdiff hk (f:=fun i => (D i).card)
  have exactAB : (D a).card+(D b).card=3 := by omega
  have exactCD : (D c).card+(D d).card=3 := by omega
  have empty (i) (im : i∈K\H) : D i=∅ := card_eq_zero.mp
    (sum_eq_zero_iff.mp (show (∑ j∈K\H,(D j).card)=0 by omega) i im)
  have hit {S : Finset V} {i j : V} (ij : G.Adj i j) (m : j∈S) : j∈mask G S i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,m⟩
  have edge {S : Finset V} {i j : V} (m : j∈mask G S i) : G.Adj i j := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have orient (i j) (ik : i∈K) (jk : j∈K) (ij : G.Adj i j) (both : (D i).card+(D j).card=3) :
      ∃ s h : V,({s,h}:Finset V)={i,j} ∧ s∈K ∧ h∈K ∧ G.Adj s h ∧ (D s).card=2 ∧ D h={s} ∧ (G.Adj q s ∨ G.Adj q h) := by
    have dj := card_pos.mpr (show (D j).Nonempty from ⟨i,hit ij.symm ik⟩)
    have di := card_pos.mpr (show (D i).Nonempty from ⟨j,hit ij jk⟩)
    have one (x y : V) (xy : G.Adj x y) (yk : y∈K) (n : (D x).card=1) : D x={y} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (show y∈D x from hit xy yk)) (by rw [card_singleton,n])).symm
    have touches := (sums i ik j jk ij).2 both
    by_cases h : (D i).card=2
    · exact ⟨i,j,rfl,ik,jk,ij,h,one j i ij.symm ik (by omega),touches⟩
    · exact ⟨j,i,by ext z; simp [or_comm],jk,ik,ij.symm,by omega,one i j ij jk (by omega),touches.symm⟩
  obtain ⟨s,h,shP,sm,hm,sh,ds,dh,touchS⟩ := orient a b ak bk ab exactAB
  obtain ⟨t,k,tkQ,tm,km,tk,dt,dk',touchT⟩ := orient c d ck dk cd exactCD
  change ({s,h}:Finset V)=P at shP
  change ({t,k}:Finset V)=Q at tkQ
  have p1 : s∈P := shP ▸ mem_insert_self ..
  have p3 : t∈Q := tkQ ▸ mem_insert_self ..
  have apart (i) (im : i∈P) (j) (jm : j∈Q) : i≠j := fun e => disjoint_left.mp part (e ▸ im) jm
  have noTri {x y} (xy : G.Adj x y) (qx : G.Adj q x) (qy : G.Adj q y) :=
    neighbor_independent G sat.prop q x y ((G.mem_neighborFinset _ _).mpr qx) ((G.mem_neighborFinset _ _).mpr qy) xy
  have pop (x y) (adj : G.Adj x y) (cover : G.Adj q x ∨ G.Adj q y) (xk : x∈K) (yk : y∈K) :
      (({x,y}:Finset V)∩J q).card=1 := by
    rcases cover with m|m
    · have inX := hit m (mem_erase.mp xk).2
      have outY : y∉J q := fun ym => noTri adj m (edge ym)
      have e : ({x,y}:Finset V)∩J q={x} := by ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind
      rw [e,card_singleton]
    · have inY := hit m (mem_erase.mp yk).2
      have outX : x∉J q := fun xm => noTri adj (edge xm) m
      have e : ({x,y}:Finset V)∩J q={y} := by ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind
      rw [e,card_singleton]
  have hc : H.card=4 := by change (P∪Q).card=4; rw [card_union_of_disjoint part,←shP,←tkQ,card_pair sh.ne,card_pair tk.ne]
  have dist : (H∩J q).card=2 := by
    change ((P∪Q)∩J q).card=2
    rw [union_inter_distrib_right,card_union_of_disjoint (part.mono inter_subset_left inter_subset_left),←shP,←tkQ,
      pop s h sh touchS sm hm,pop t k tk touchT tm km]
  have kq : J q⊆K := fun i im => mem_erase.mpr ⟨(edge im).ne.symm,(mem_inter.mp im).2⟩
  have nz : (K\(H∪J q)).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (union_subset hk kq),kc,card_union,three,hc,dist]
    decide
  obtain ⟨z,zm⟩ := nz
  have ⟨zk,zo⟩ := mem_sdiff.mp zm
  have lift (x) (off : ¬G.Adj q x) : J x=D x := by
    ext i
    simp only [J,D,mask,K,mem_inter,mem_erase,G.mem_neighborFinset]
    exact ⟨fun m => ⟨m.1,fun e => off (e ▸ m.1.symm),m.2⟩,fun m => ⟨m.1,m.2.2⟩⟩
  have jz : J z=∅ := (lift z (fun e => zo (mem_union_right _ (hit e (mem_erase.mp zk).2)))).trans
    (empty z (mem_sdiff.mpr ⟨zk,fun m => zo (mem_union_left _ m)⟩))
  have close (x y) (xk : x∈K) (yk : y∈K) (xy : G.Adj x y) (dx : (D x).card=2) (dy : D y={x})
      (qx : G.Adj q x) : False := by
    have m : q∈J x := hit qx.symm qf
    have eq : (J x).erase q=D x := by ext i; simp [J,D,mask,K,and_assoc,and_comm]
    have card := card_erase_add_one m
    rw [eq,dx] at card
    exact bad (adjacent_sevens_six_full_leaf_isolate_cut_86 G sat order mass cap uv du dv size x (mem_erase.mp xk).2 (deg x xk)
      card.symm y (mem_erase.mp yk).2 (deg y yk) ((lift y (noTri xy qx)).trans dy) z (mem_erase.mp zk).2 (deg z zk) jz)
  by_cases qs : G.Adj q s
  · exact close s h sm hm sh ds dh qs
  by_cases qt : G.Adj q t
  · exact close t k tm km tk dt dk' qt
  have qh := touchS.resolve_left qs
  have qk := touchT.resolve_left qt
  -- The two middle vertices are joined. Otherwise every neighbor of s
  -- in K would equal its own leaf, contradicting its degree two.
  have st : G.Adj s t := by
    by_contra off
    have small : D s⊆{h} := by
      intro i im
      have ik := (mem_inter.mp im).2
      have si := edge im
      have ih : i∈H := by by_contra no; exact (notMem_empty s) (empty i (mem_sdiff.mpr ⟨ik,no⟩) ▸ hit si.symm sm)
      rcases mem_union.mp ih with l|r
      · rcases mem_insert.mp (shP.symm ▸ l) with e|m
        · exact False.elim (si.ne e.symm)
        · exact m
      · rcases mem_insert.mp (tkQ.symm ▸ r) with e|m
        · exact False.elim (off (e ▸ si))
        · have e := mem_singleton.mp m
          have hitK : s∈D k := hit (e ▸ si.symm) sm
          exact False.elim (apart s p1 t p3 (mem_singleton.mp (dk' ▸ hitK)))
    have n := card_le_card small; rw [ds,card_singleton] at n; omega
  obtain ⟨color⟩ := adjacent_sevens_eight_edges_bipartite_86 G sat.prop order mass cap uv du dv (by rw [size]; decide)
  let paint (x : V) (xf : x∈F) : Fin 2 := color ⟨x,xf⟩
  have flip {x y} (xf : x∈F) (yf : y∈F) (xy : G.Adj x y) : paint x xf≠paint y yf :=
    color.valid (show (G.induce (F:Set V)).Adj ⟨x,xf⟩ ⟨y,yf⟩ from xy)
  have a1 := flip qf (mem_erase.mp hm).2 qh
  have a2 := flip (mem_erase.mp hm).2 (mem_erase.mp sm).2 sh.symm
  have a3 := flip (mem_erase.mp sm).2 (mem_erase.mp tm).2 st
  have a4 := flip (mem_erase.mp tm).2 (mem_erase.mp km).2 tk
  have a5 := flip (mem_erase.mp km).2 qf qk.symm
  omega

#print axioms adjacent_sevens_six_three_matching_cut_86

open private extend_stars from TwoStars

-- In two disjoint stars, fix the full center and its three leaves at zero cost.
-- The two orientations of the marked star together cost only 25 central edges.
private theorem disjoint_marked_stars (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := mask G F
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (J s).card=3 → (J t).card=3 →
    G.degree t=7 → (∀ i∈F,i≠t → G.degree i=8) → Disjoint (J s) (J t) →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F J s sf t tf ne st ds dt seven reg dis cov
  let r := (J s∩J t).card
  have empty : r=0 := by simp [r,disjoint_iff_inter_eq_empty.mp dis]
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  let L := J s
  let M := J t\L
  let A := W s
  let B := C\A
  have ls : L⊆F := inter_subset_right
  have ms : M⊆F := fun i im => (mem_inter.mp (mem_sdiff.mp im).1).2
  have lm : Disjoint L M := disjoint_left.mpr fun _ l m => (mem_sdiff.mp m).2 l
  have lcard : L.card=3 := ds
  have mc := card_sdiff_add_card_inter (J t) L
  rw [inter_comm (J t) L] at mc
  change M.card+r=(J t).card at mc
  rw [dt] at mc
  have sj (i) (im : i∈L) := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
  have tj (i) (im : i∈M) := (G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_sdiff.mp im).1).1
  have sl : s∉L := fun h => (sj s h).ne rfl
  have tl : t∉L := fun h => st (sj t h)
  have sm : s∉M := fun h => st (tj s h).symm
  have tm : t∉M := fun h => (tj t h).ne rfl
  let R : Finset V := {s,t}
  have roots : R⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have lsR : Disjoint L R := disjoint_left.mpr fun i im ir => (mem_insert.mp ir).elim (fun e => sl (e ▸ im))
    (fun e => tl ((mem_singleton.mp e) ▸ im))
  have msR : Disjoint M R := disjoint_left.mpr fun i im ir => (mem_insert.mp ir).elim (fun e => sm (e ▸ im))
    (fun e => tm ((mem_singleton.mp e) ▸ im))
  have ind (x) : Independent G (G.neighborFinset x) := fun i im j jm => neighbor_independent G ht x i j im jm
  have iw (x) : Independent G (W x) := fun i im j jm => ind x i (mem_inter.mp im).1 j (mem_inter.mp jm).1
  have iR : Independent G R := by
    intro i im j jm ij
    simp only [R,mem_insert,mem_singleton] at im jm
    rcases im with rfl|rfl <;> rcases jm with rfl|rfl <;> first | exact ij.ne rfl | exact st ij | exact st ij.symm
  have iLeaves : Independent G (L∪M) := by
    intro i im j jm ij
    have off := disjoint_left.mp (disjoint_union_left.mpr ⟨lsR,msR⟩)
    have h := cov i (union_subset ls ms im) j (union_subset ls ms jm) ij
    have hit : i∈R ∨ j∈R := by simpa only [R,mem_insert,mem_singleton,or_assoc] using h
    exact hit.elim (off im) (off jm)
  have ⟨_,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change C.card=12 at cc
  have rows (i) (im : i∈F) : (W i).card+(J i).card=G.degree i := by
    have h := row i im
    change (W i).card+((J i).card+(8-G.degree i))=8 at h
    have := cap i; omega
  have ac : A.card=5 := by have h := rows s sf; rw [reg s sf ne] at h; change (W s).card=5; omega
  have tc : (W t).card=4 := by have h := rows t tf; omega
  have as' : A⊆C := inter_subset_right
  have bs' : B⊆C := sdiff_subset
  have bc : B.card=7 := by change (C\A).card=7; rw [card_sdiff_of_subset as',cc,ac]
  have join : A∪B=C := union_sdiff_of_subset as'
  have ab : Disjoint A B := disjoint_left.mpr fun _ am bm => (mem_sdiff.mp bm).2 am
  have other (i) (im : i∈F) (is' : i≠s) (it : i≠t) : J i⊆R := by
    intro j jm
    have h := cov i im j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    simpa only [R,mem_insert,mem_singleton] using (h.resolve_left is').resolve_left it
  have nz : (L\J t).Nonempty := card_pos.mp (by
    have h := card_sdiff_add_card_inter L (J t); change (L\J t).card+r=L.card at h; omega)
  obtain ⟨z,zm⟩ := nz
  obtain ⟨zl,zt⟩ := mem_sdiff.mp zm
  have sz := sj z zl
  have zf := ls zl
  have zt' : z≠t := fun e => tl (e ▸ zl)
  have jz : J z={s} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sz.symm,sf⟩))
    intro i im
    rcases mem_insert.mp (other z zf sz.ne.symm zt' im) with e|e
    · exact mem_singleton.mpr e
    · have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      exact False.elim (zt (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_singleton.mp e) ▸ zi.symm),zf⟩))
  have zw : W z=B := by
    apply eq_of_subset_of_card_le (fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun a =>
      disjoint_left.mp (mask_disjoint G ht C sz) a im⟩)
    change B.card≤(W z).card
    have h := rows z zf; rw [jz,card_singleton,reg z zf zt'] at h; omega
  have ib : Independent G B := zw ▸ iw z
  have zero (i) (im : i∈L) : (mask G A i).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
    ind s i (mem_inter.mp im).1 j (mem_inter.mp (mem_inter.mp jm).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
  have zeroL := sum_eq_zero zero
  have zeroS : (mask G B s).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
    (mem_sdiff.mp (mem_inter.mp jm).2).2 (mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_sdiff.mp (mem_inter.mp jm).2).1⟩))
  have partition (i : V) : (mask G A i).card+(mask G B i).card=(W i).card := by
    have h := mask_add G i A B ab
    rw [join] at h
    exact h.symm
  have per (i) (im : i∈M) : (mask G A i).card+(mask G B i).card≤7 := by
    have ti := tj i im
    have jt : t∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ti.symm,tf⟩
    have p := card_pos.mpr (show (J i).Nonempty from ⟨t,jt⟩)
    have w := rows i (ms im); have := cap i
    rw [partition]; omega
  have total := sum_le_sum (s:=M) per
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show M.card=3 by omega] at total
  have center := partition t
  rw [tc] at center
  by_cases flip : (mask G A t).card+(∑ i∈M,(mask G B i).card)≤12
  · have ix : Independent G (insert t L) := by
      intro i im j jm ij
      have no (x) (xm : x∈L) (tx : G.Adj t x) := disjoint_left.mp dis xm (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tx,ls xm⟩)
      rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with g|g
      · exact ij.ne (h.trans g.symm)
      · exact no j g (h ▸ ij)
      · exact no i h (g ▸ ij.symm)
      · exact ind s i (mem_inter.mp h).1 j (mem_inter.mp g).1 ij
    have iy : Independent G (insert s M) := by
      intro i im j jm ij
      have no (x) (xm : x∈M) (sx : G.Adj s x) := (mem_sdiff.mp xm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx,ms xm⟩)
      rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with g|g
      · exact ij.ne (h.trans g.symm)
      · exact no j g (h ▸ ij)
      · exact no i h (g ▸ ij.symm)
      · exact ind t i (mem_inter.mp (mem_sdiff.mp h).1).1 j (mem_inter.mp (mem_sdiff.mp g).1).1 ij
    have sep : Disjoint (insert t L) (insert s M) := disjoint_left.mpr fun i im jm => by
      rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with d|d
      · exact ne (d.symm.trans h)
      · exact tm (h ▸ d)
      · exact sl (d ▸ h)
      · exact disjoint_left.mp lm h d
    have count : (insert t L).card+(insert s M).card+r=8 := by rw [card_insert_of_notMem tl,card_insert_of_notMem sm]; omega
    obtain ⟨c,h⟩ := extend_stars G ht order cap uv du dv A B (insert t L) (insert s M) join ac bc ab (insert_subset tf ls)
      (insert_subset sf ms) sep (iw s) ib ix iy r count
    rw [sum_insert tl,sum_insert sm,zeroL,zeroS,empty] at h
    exact ⟨c,by omega⟩
  · have count : (L∪M).card+R.card+r=8 := by
      change (L∪M).card+({s,t}:Finset V).card+r=8
      rw [card_union_of_disjoint lm,card_pair ne]; omega
    obtain ⟨c,h⟩ := extend_stars G ht order cap uv du dv A B (L∪M) R join ac bc ab (union_subset ls ms) roots
      (disjoint_union_left.mpr ⟨lsR,msR⟩) (iw s) ib iLeaves iR r count
    change lossOn G univ c≤2*((∑ i∈L∪M,(mask G A i).card)+(∑ i∈({s,t}:Finset V),(mask G B i).card)+4*r+5) at h
    rw [sum_union lm,zeroL,sum_pair ne,zeroS,empty] at h
    exact ⟨c,by omega⟩

set_option maxHeartbeats 1400000 in
/-- Only an adjacent double star and a complete two-by-three bipartite
component can survive when the marked seven has three residual neighbors. -/
theorem adjacent_sevens_six_three_shapes_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (J q).card=3 →
    ∃ t∈F.erase q,G.degree t=8 ∧
      (∀ x∈F,∀ y∈F,G.Adj x y → x=q ∨ x=t ∨ y=q ∨ y=t) ∧
      ((G.Adj q t ∧ (J t).card=4 ∧ (F\(J q∪J t)).card=1 ∧
          ∃ a∈(J q).erase t,∃ b∈(J q).erase t,a≠b ∧ G.neighborFinset a=G.neighborFinset b) ∨
       (¬G.Adj q t ∧ J q=J t ∧ (F\(insert q (insert t (J q)))).card=3)) := by
  classical
  intro F J size q qf dq three
  let K := F.erase q
  let D := mask G K
  obtain ⟨_,⟨r,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have eq : q=r := by by_contra ne; have := reg q qf ne; omega
  subst r
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have kc : K.card=7 := by change (F.erase q).card=7; rw [card_erase_of_mem qf,fc]
  obtain ⟨t,tm,coverK⟩ := star_of_no_matching G sat.prop K (card_pos.mp (by omega)) (fun a ak b bk c ck d dk ab cd dis =>
    bad (adjacent_sevens_six_three_matching_cut_86 G sat order mass cap uv du dv size q qf dq three a ak b bk c ck d dk ab cd dis))
  obtain ⟨tq,tf⟩ := mem_erase.mp tm
  have dt := reg t tf tq
  have cov (x) (xf : x∈F) (y) (yf : y∈F) (xy : G.Adj x y) : x=q ∨ x=t ∨ y=q ∨ y=t := by
    by_cases xq : x=q
    · exact Or.inl xq
    by_cases yq : y=q
    · exact Or.inr (Or.inr (Or.inl yq))
    rcases coverK x (mem_erase.mpr ⟨xq,xf⟩) y (mem_erase.mpr ⟨yq,yf⟩) xy with e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))
  have ind : Independent G (K.erase t) := fun x xm y ym xy =>
    (coverK x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 xy).elim (mem_erase.mp xm).1 (mem_erase.mp ym).1
  have peel := remove_vertex_volume G F qf
  change (∑ i∈F,(J i).card)=(∑ i∈K,(D i).card)+2*(J q).card at peel
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [size] at vol
  have peelT := remove_vertex_volume G K tm
  rw [independent_zero G _ ind] at peelT
  change (∑ i∈K,(D i).card)=0+2*(D t).card at peelT
  have ht3 : (D t).card=3 := by omega
  have erased : (J t).erase q=D t := by ext i; simp [J,D,mask,K,and_assoc,and_comm]
  have hit {i j : V} (ij : G.Adj i j) (jf : j∈F) : j∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jf⟩
  have edge {i j : V} (jm : j∈J i) : G.Adj i j := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
  have incl : J q∪J t⊆F := union_subset inter_subset_right inter_subset_right
  have zero (x) (xf : x∈F) (xq : x≠q) (xt : x≠t) (out : x∉J q∪J t) : J x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    rcases ((cov x xf y (mem_inter.mp ym).2 (edge ym)).resolve_left xq).resolve_left xt with e|e
    · exact out (mem_union_left _ (hit (e ▸ (edge ym).symm) xf))
    · exact out (mem_union_right _ (hit (e ▸ (edge ym).symm) xf))
  refine ⟨t,tm,dt,cov,?_⟩
  by_cases qt : G.Adj q t
  · have tt := card_erase_add_one (hit qt.symm qf)
    rw [erased,ht3] at tt
    have four : (J t).card=4 := tt.symm
    have dis : Disjoint (J q) (J t) := mask_disjoint G sat.prop F qt
    have one : (F\(J q∪J t)).card=1 := by rw [card_sdiff_of_subset incl,fc,card_union_of_disjoint dis,three,four]
    obtain ⟨z,isol⟩ := card_eq_one.mp one
    have zm : z∈F\(J q∪J t) := isol.symm ▸ mem_singleton_self _
    have ⟨zf,out⟩ := mem_sdiff.mp zm
    have zq : z≠q := fun e => out (mem_union_right _ (e ▸ hit qt.symm qf))
    have zt : z≠t := fun e => out (mem_union_left _ (e ▸ hit qt tf))
    have jz := zero z zf zq zt out
    obtain twin|⟨a,af,b,bf,ne,qa,qb,twin⟩ := adjacent_sevens_six_isolate_exchange_86 G sat order mass cap uv du dv bad size q qf dq z zf
      (reg z zf zq) jz
    · obtain ⟨w,wf,wz,same⟩ := twin
      have jw : J w=∅ := (congrArg (fun S : Finset V => S∩F) same).trans jz
      have far {x} (xf : x∈F) (e : w∈J x) : False := (notMem_empty x) (jw ▸ hit (edge e).symm xf)
      have wm : w∈F\(J q∪J t) := mem_sdiff.mpr ⟨wf,fun h => (mem_union.mp h).elim (far qf) (far tf)⟩
      exact False.elim (wz (mem_singleton.mp (isol ▸ wm)))
    · have low (x) (xf : x∈F) (qx : G.Adj q x) (xt : x≠t) : J x⊆{q} := by
        intro y ym
        rcases ((cov x xf y (mem_inter.mp ym).2 (edge ym)).resolve_left qx.ne.symm).resolve_left xt with e|e
        · exact mem_singleton.mpr e
        · exact False.elim (neighbor_independent G sat.prop q x t ((G.mem_neighborFinset _ _).mpr qx)
            ((G.mem_neighborFinset _ _).mpr qt) (e ▸ edge ym))
      have same := congrArg (fun S : Finset V => (S∩F).card) twin
      change (J a).card=(J b).card at same
      have diff (x y) (xf : x∈F) (qx : G.Adj q x) (xy : x≠y) (cards : (J x).card=(J y).card) : y≠t := by
        intro eq
        have l := card_le_card (low x xf qx (eq ▸ xy))
        rw [card_singleton,cards,eq,four] at l
        contradiction
      exact Or.inl ⟨qt,four,one,a,mem_erase.mpr ⟨diff b a bf qb ne.symm same.symm,hit qa af⟩,
        b,mem_erase.mpr ⟨diff a b af qa ne same,hit qb bf⟩,ne,twin⟩
  · have tqoff : q∉J t := fun m => qt (edge m).symm
    have jt : (J t).card=3 := by rwa [←erased,erase_eq_of_notMem tqoff] at ht3
    have reverse (x) (xf : x∈F) (y) (yf : y∈F) (xy : G.Adj x y) : x=t ∨ x=q ∨ y=t ∨ y=q := by
      have h := cov x xf y yf xy
      clear * - h
      tauto
    have meet : ¬Disjoint (J t) (J q) := fun dis =>
      bad (disjoint_marked_stars G sat.prop order cap uv du dv t tf q qf tq (fun e => qt e.symm) jt three dq reg dis reverse)
    have centers : ({q,t}:Finset V)⊆F := insert_subset qf (singleton_subset_iff.mpr tf)
    have away : Disjoint ({q,t}:Finset V) (J q∪J t) := by
      apply Finset.disjoint_left.mpr
      intro i im jm
      rcases mem_insert.mp im with e|m
      · rcases mem_union.mp (e ▸ jm) with n|n
        · exact (edge n).ne rfl
        · exact tqoff n
      · rcases mem_union.mp (mem_singleton.mp m ▸ jm) with n|n
        · exact qt (edge n)
        · exact (edge n).ne rfl
    have isolate : (F\(({q,t}:Finset V)∪(J q∪J t))).Nonempty := by
      have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp meet)
      apply card_pos.mp
      rw [card_sdiff_of_subset (union_subset centers incl),fc,card_union_of_disjoint away,card_pair tq.symm,card_union,three,jt]
      rw [inter_comm (J q) (J t)]
      omega
    obtain ⟨z,zm⟩ := isolate
    obtain ⟨zf,out⟩ := mem_sdiff.mp zm
    have zq : z≠q := fun e => out (mem_union_left _ (mem_insert.mpr (Or.inl e)))
    have zt : z≠t := fun e => out (mem_union_left _ (mem_insert_of_mem (mem_singleton.mpr e)))
    have jz := zero z zf zq zt fun m => out (mem_union_right _ m)
    have equal : J q=J t := by
      apply Eq.symm
      apply eq_of_subset_of_card_le _ (by omega)
      intro h hm
      by_contra off
      have hf := (mem_inter.mp hm).2
      have th := edge hm
      have hq : h≠q := fun e => tqoff (e ▸ hm)
      have leaf : J h={t} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr (hit th.symm tf))
        intro y ym
        rcases ((cov h hf y (mem_inter.mp ym).2 (edge ym)).resolve_left hq).resolve_left th.ne.symm with e|e
        · exact False.elim (off (hit (e ▸ (edge ym).symm) hf))
        · exact mem_singleton.mpr e
      exact bad (adjacent_sevens_six_full_leaf_isolate_cut_86 G sat order mass cap uv du dv size t tf dt jt h hf (reg h hf hq) leaf z zf (reg z zf zq) jz)
    have jsub : J q⊆F := inter_subset_right
    have qc : q∉insert t (J q) := fun m => (mem_insert.mp m).elim tq.symm (fun n => (edge n).ne rfl)
    refine Or.inr ⟨qt,equal,?_⟩
    rw [card_sdiff_of_subset (insert_subset qf (insert_subset tf jsub)),fc,card_insert_of_notMem qc,
      card_insert_of_notMem (fun m => qt (edge m)),three]

#print axioms adjacent_sevens_six_three_shapes_86

end Erdos23AdjacentNine
