import LeafCut

/-! Four residual neighbors of the marked degree-seven vertex. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine

private def profile (n a i j k : ℕ) : Bool :=
  let b := n-a
  let c := 6-a
  let d := 6-b
  let l := 8-(i+j+k)
  !(decide (a≤n ∧ b≤6 ∧ i≤a ∧ j≤b ∧ k≤c ∧ l≤d ∧ i+j+k≤8) &&
    decide (16+i*l+j*k≤a*d+b*c)) ||
    decide ((n=5 → min a b=0 ∨ (min a b=1 ∧ (i+j≤2 ∨ i+j=5))) ∧
      (n=6 → min (a+d) (b+c)≤2 ∨ (min (a+d) (b+c)≤4 ∧ min (i+j) (k+l)≤2)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem profile_table : ∀ h : Fin 2,∀ a i j k : Fin 7,
    profile (5+h.val) a.val i.val j.val k.val=true := by decide +kernel

private theorem counts {n a b c d i j k l : ℕ}
    (sizes : a+b=n ∧ a+c=6 ∧ b+d=6) (range : n=5 ∨ n=6)
    (cells : i≤a ∧ j≤b ∧ k≤c ∧ l≤d) (total : i+j+k+l=8)
    (edges : 16+i*l+j*k≤a*d+b*c) :
    (n=5 → min a b=0 ∨ (min a b=1 ∧ (i+j≤2 ∨ i+j=5))) ∧
    (n=6 → min (a+d) (b+c)≤2 ∨ (min (a+d) (b+c)≤4 ∧ min (i+j) (k+l)≤2)) := by
  have test := profile_table ⟨n-5,by omega⟩ ⟨a,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  change profile (5+(n-5)) a i j k=true at test
  rw [show 5+(n-5)=n by omega] at test
  simpa [imp_iff_not_or,profile,show n-a=b by omega,show 6-a=c by omega,show 6-b=d by omega,
    show 8-(i+j+k)=l by omega,show a≤n by omega,show b≤6 by omega,
    cells.1,cells.2.1,cells.2.2.1,cells.2.2.2,show i+j+k≤8 by omega,edges] using test

open scoped Classical
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame independent_zero from AdjacentNine
open private root_sides side_volume cell_capacity from BicliqueRoot
open private price_isolates from SixDoubleStar

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two bipartitions of a sixteen-edge center and an independent eight-set
constrain both the price of orienting the roots and that of restoring an isolate. -/
private theorem crossing_partitions {C U D A B T : Finset V}
    (ud : U∪D=C) (ds : Disjoint U D) (uc : U.card=6) (dc : D.card=6)
    (iu : Independent G U) (id' : Independent G D)
    (ab : A∪B=C) (apart : Disjoint A B) (ia : Independent G A) (ib : Independent G B)
    (range : A.card=5 ∨ A.card=6) (edges : (G.induce (C:Set V)).edgeFinset.card=16)
    (ts : T⊆C) (tc : T.card=8) (it : Independent G T) :
    let a := (A∩U).card
    let b := (A∩D).card
    let price := min (a+(B∩D).card) (b+(B∩U).card)
    (A.card=5 → min a b=0 ∨ (min a b=1 ∧ ((A∩T).card≤2 ∨ (A∩T).card=5))) ∧
    (A.card=6 → price≤2 ∨ (price≤4 ∧ min (A∩T).card (B∩T).card≤2)) := by
  classical
  have halves (P : Finset V) (ps : P⊆C) : P∩U∪P∩D=P := by rw [←inter_union_distrib_left,ud,inter_eq_left.mpr ps]
  have column (P : Finset V) (ps : P⊆C) : A∩P∪B∩P=P := by rw [←union_inter_distrib_right,ab,inter_eq_right.mpr ps]
  have colU := column U (ud ▸ subset_union_left)
  have colD := column D (ud ▸ subset_union_right)
  have rowA := halves A (ab ▸ subset_union_left)
  have rowB := halves B (ab ▸ subset_union_right)
  have across (P : Finset V) : Disjoint (P∩U) (P∩D) := ds.mono inter_subset_right inter_subset_right
  have down (P : Finset V) : Disjoint (A∩P) (B∩P) := apart.mono inter_subset_left inter_subset_left
  have opp (P Q : Finset V) (join : P∪Q=C) (ip : Independent G P) (x) (xm : x∈P∩D) :
      mask G U x⊆mask G (Q∩U) x := by
    intro y ym
    obtain ⟨yn,yu⟩ := mem_inter.mp ym
    have m : y∈C := ud ▸ mem_union_left D yu
    have yq := (mem_union.mp (join.symm ▸ m)).resolve_left fun yp => ip x (mem_inter.mp xm).1 y yp ((G.mem_neighborFinset _ _).mp yn)
    exact mem_inter.mpr ⟨yn,mem_inter.mpr ⟨yq,yu⟩⟩
  have sumsA := sum_le_sum (s:=A∩D) fun x xm => card_le_card (opp A B ab ia x xm)
  have sumsB := sum_le_sum (s:=B∩D) fun x xm => card_le_card (opp B A (union_comm B A ▸ ab) ib x xm)
  have vol := side_volume G ud ds iu id' edges
  have vert := sum_union (f:=fun x => (mask G U x).card) (down D)
  rw [colD,vol] at vert
  have left := cell_capacity G (A∩D) (B∩U) T it
  have right := cell_capacity G (B∩D) (A∩U) T it
  rw [Nat.mul_comm ((B∩D)∩T).card,Nat.mul_comm (B∩D).card] at right
  have cells (P : Finset V) : (P∩T).card≤P.card := card_le_card inter_subset_left
  have part (P Q : Finset V) (s : Disjoint P Q) :
      (P∩T).card+(Q∩T).card=((P∪Q)∩T).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (s.mono inter_subset_left inter_subset_left)]
  have hA := part _ _ (across A)
  have hB := part _ _ (across B)
  have all' := part _ _ apart
  rw [rowA] at hA
  rw [rowB] at hB
  rw [ab,inter_eq_right.mpr ts,tc] at all'
  have sizes : (A∩U).card+(A∩D).card=A.card ∧ (A∩U).card+(B∩U).card=6 ∧ (A∩D).card+(B∩D).card=6 := by
    rw [←card_union_of_disjoint (across A),←card_union_of_disjoint (down U),←card_union_of_disjoint (down D),rowA,colU,colD,uc,dc]
    simp
  have h := counts sizes range ⟨cells _,cells _,cells _,cells _⟩ (by omega) (by omega)
  rwa [hA,hB] at h

-- Read the four intersections as actual neighborhood counts at u,v,z.
private theorem root_profile (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) :
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B : Finset V,A∪B=C → Disjoint A B → Independent G A → Independent G B →
    (A.card=5 ∨ A.card=6) → (G.induce (C:Set V)).edgeFinset.card=16 →
    ∀ z : V,(mask G C z).card=8 →
    let a := (mask G A u).card
    let b := (mask G A v).card
    let price := min (a+(mask G B v).card) (b+(mask G B u).card)
    (A.card=5 → min a b=0 ∨ (min a b=1 ∧ ((mask G A z).card≤2 ∨ (mask G A z).card=5))) ∧
    (A.card=6 → price≤2 ∨ (price≤4 ∧ min (mask G A z).card (mask G B z).card≤2)) := by
  classical
  intro C A B join sep ia ib range edges z tc
  obtain ⟨split,apart,uc,dc,iu,id'⟩ := root_sides G ht uv du dv
  let T := mask G C z
  have it : Independent G T := fun i im j jm => neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have h := crossing_partitions G split apart uc dc iu id' join sep ia ib range edges (show T⊆C from inter_subset_right) tc it
  have eqR (P : Finset V) (ps : P⊆C) (r s : V) (sc : s∉C) :
      P∩(G.neighborFinset r).erase s=mask G P r := by
    ext i
    simp only [mask,mem_inter,mem_erase]
    exact ⟨fun k => ⟨k.2.2,k.1⟩,fun k => ⟨k.2,fun e => sc (e ▸ ps k.2),k.1⟩⟩
  have eqT (P : Finset V) (ps : P⊆C) : P∩T=mask G P z := by
    ext i
    simp only [T,mask,mem_inter]
    exact ⟨fun k => ⟨k.2.1,k.1⟩,fun k => ⟨k.2,k.1,ps k.2⟩⟩
  have uc' : u∉C := by simp [C]
  have vc' : v∉C := by simp [C]
  have ac : A⊆C := join ▸ subset_union_left
  have bc : B⊆C := join ▸ subset_union_right
  simpa only [eqR A ac u v vc',eqR A ac v u uc',eqR B bc u v vc',eqR B bc v u uc',eqT A ac,eqT B bc] using h

open private shift_into from AdjacentNine
open private central_row from FiveCenters

-- Starting with the independent neighborhood of t, move a root, or the
-- root and the residual isolate, to the same side.
private theorem move_pair {S : Finset V} {r z : V} (mass : G.edgeFinset.card=86)
    (iS : Independent G S) (volume : 62≤∑ i∈S,G.degree i) (rs : r∉S) (zs : z∉S)
    (rz : r≠z) (no : ¬G.Adj r z) (dr : G.degree r=7) (dz : G.degree z=8)
    (cheap : (mask G S r).card=0 ∨ ((mask G S r).card≤1 ∧ (mask G S z).card≤3)) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  have base := independent_identity G S iS
  rw [mass] at base
  rcases cheap with zero|pair
  · have step := shift_into G S {r} (disjoint_singleton_right.mpr rs)
      (show Independent G {r} by intro i im j jm; rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _)
    rw [sum_singleton,sum_singleton,dr,zero] at step
    exact ⟨fun x => decide (x∈S∪{r}),by omega⟩
  · have ind : Independent G {r,z} := by
      intro i im j jm
      simp only [mem_insert,mem_singleton] at im jm
      rcases im with rfl|rfl <;> rcases jm with rfl|rfl
      all_goals first | exact G.loopless.irrefl _ | exact no | exact fun e => no e.symm
    have step := shift_into G S {r,z} (disjoint_insert_right.mpr ⟨rs,disjoint_singleton_right.mpr zs⟩) ind
    rw [sum_pair rz,sum_pair rz,dr,dz] at step
    exact ⟨fun x => decide (x∈S∪{r,z}),by omega⟩

set_option maxHeartbeats 1600000 in
/-- If the residual degree-seven vertex has four residual neighbors, the
whole graph admits a coloring with at most seventeen monochromatic edges. -/
theorem adjacent_sevens_six_four_marked_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (G.neighborFinset q∩F).card=4 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size q qf dq four
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
  let W := mask G C
  let K := F.erase q
  obtain ⟨edges,⟨q',_,_,reg⟩,w,wc,dw,creg⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have qq : q=q' := by by_contra ne; have := reg q qf ne; omega
  subst q'
  obtain ⟨t,tk,kt,cov,shape⟩ := adjacent_sevens_six_hub_shapes_86 G sat order mass cap uv du dv bad size q qf four
  have ⟨tq,tf⟩ := mem_erase.mp tk
  have dt := reg t tf tq
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change C.card=12 at cc
  change F.card=8 at fc
  change (J q).card=4 at four
  have widths (i) (im : i∈F) : (W i).card+(J i).card=G.degree i := by
    have h := row i im
    change (W i).card+((J i).card+(8-G.degree i))=8 at h
    have := cap i; omega
  have wq : (W q).card=3 := by have := widths q qf; omega
  have free (P : Finset V) (i : V) : Independent G (mask G P i) := fun x xm y ym =>
    neighbor_independent G sat.prop i x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have edge {P : Finset V} {i j : V} (m : j∈mask G P i) : G.Adj i j := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have hit {P : Finset V} {i j : V} (e : G.Adj i j) (jm : j∈P) : j∈mask G P i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩
  have cover (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) : i=q ∨ i=t ∨ j=q ∨ j=t := by
    by_cases eq : i=q
    · exact Or.inl eq
    by_cases e : j=q
    · exact Or.inr (Or.inr (Or.inl e))
    rcases cov i (mem_erase.mpr ⟨eq,im⟩) j (mem_erase.mpr ⟨e,jm⟩) ij with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  let A := W t
  let B := C\A
  have asub : A⊆C := inter_subset_right
  have bs : B⊆C := sdiff_subset
  have join : A∪B=C := union_sdiff_of_subset asub
  have sep : Disjoint A B := sdiff_disjoint.symm
  have ia : Independent G A := free C t
  have complement (x) (xm : x∈F) (xt : G.Adj t x) (xq : x≠q)
      (bound : (J x).card+B.card≤8) : W x=B := by
    have sub : W x⊆B := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun a =>
      disjoint_left.mp (mask_disjoint G sat.prop C xt) a jm⟩
    have d := reg x xm xq
    have h := widths x xm
    exact eq_of_subset_of_card_le sub (by omega)
  change (G.neighborFinset t∩K).card=2 at kt
  obtain ⟨h,hm⟩ := card_pos.mp (show 0<(G.neighborFinset t∩K).card by omega)
  have hf := (mem_erase.mp (mem_inter.mp hm).2).2
  have hq := (mem_erase.mp (mem_inter.mp hm).2).1
  have th := edge hm
  have leafrow (x) (xf : x∈F) (xq : x≠q) (xt : x≠t) : J x⊆{q,t} := by
    intro j jm
    rcases ((cover x xf j (mem_inter.mp jm).2 (edge jm)).resolve_left xq).resolve_left xt with e|e
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_singleton.mpr e)
  rcases shape with ⟨qt,three,off⟩|⟨no,two,shared⟩
  · -- Adjacent centers form a double star and leave one isolate.
    change (J t).card=3 at three
    have ac : A.card=5 := by change (W t).card=5; have := widths t tf; omega
    have bc : B.card=7 := by rw [show B=C\A from rfl,card_sdiff_of_subset asub,cc,ac]
    have jh : J h⊆{t} := by
      intro j jm
      rcases mem_insert.mp (leafrow h hf hq th.ne.symm jm) with e|m
      · exact False.elim (off h hm (e ▸ (edge jm).symm))
      · exact m
    have wh := complement h hf th hq (by have a := card_le_card jh; rw [card_singleton] at a; omega)
    have ib : Independent G B := wh ▸ free C h
    let I := F\(J t∪J q)
    have jc : I.card=1 := by
      change (F\(J t∪J q)).card=1
      have incl : J t∪J q⊆F := union_subset inter_subset_right inter_subset_right
      have dis : Disjoint (J t) (J q) := mask_disjoint G sat.prop F qt.symm
      rw [card_sdiff_of_subset incl,fc,card_union_of_disjoint dis,three,four]
    obtain ⟨z,zm⟩ := card_pos.mp (show 0<I.card by omega)
    obtain ⟨zf,zoff⟩ := mem_sdiff.mp zm
    have zq : z≠q := fun e => zoff (mem_union_left _ (e ▸ hit qt.symm qf))
    have zt : z≠t := fun e => zoff (mem_union_right _ (e ▸ hit qt tf))
    have jz : J z=∅ := eq_empty_iff_forall_notMem.mpr fun j jm => by
      rcases ((cover z zf j (mem_inter.mp jm).2 (edge jm)).resolve_left zq).resolve_left zt with e|e
      · exact zoff (mem_union_right _ (hit (e ▸ (edge jm).symm) zf))
      · exact zoff (mem_union_left _ (hit (e ▸ (edge jm).symm) zf))
    have dz := reg z zf zq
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
    have nz : z∉S := fun m => zoff (mem_union_left _ (mem_inter.mpr ⟨m,zf⟩))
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
  · -- Nonadjacent centers have two common leaves and two isolates.
    change (J t).card=2 at two
    have ac : A.card=6 := by change (W t).card=6; have := widths t tf; omega
    have bc : B.card=6 := by rw [show B=C\A from rfl,card_sdiff_of_subset asub,cc,ac]
    have sub : J t⊆J q := by
      intro i m
      have iq : i≠q := fun e => no (e ▸ (edge m).symm)
      exact hit (shared i (hit (edge m) (mem_erase.mpr ⟨iq,(mem_inter.mp m).2⟩))) (mem_inter.mp m).2
    have sharedRow (x) (xm : x∈J t) : W x=B := by
      have xf := (mem_inter.mp xm).2
      have xq : x≠q := fun e => no (e ▸ (edge xm).symm)
      have k := card_le_card (leafrow x xf xq (edge xm).ne.symm)
      rw [card_pair tq.symm] at k
      exact complement x xf (edge xm) xq (by omega)
    have ht' : h∈J t := hit th hf
    have wh := sharedRow h ht'
    have ib : Independent G B := wh ▸ free C h
    have qa : W q⊆A := by
      intro i m
      apply (mem_union.mp (join.symm ▸ (mem_inter.mp m).2)).resolve_right
      exact fun b => disjoint_left.mp (mask_disjoint G sat.prop C (edge (sub ht'))) m (show i∈W h from wh.symm ▸ b)
    let X := J q
    let Y : Finset V := {q,t}
    let I := F\(X∪Y)
    have yf : Y⊆F := insert_subset qf (singleton_subset_iff.mpr tf)
    have xf : X⊆F := inter_subset_right
    have apart : Disjoint X Y := disjoint_left.mpr fun i m y => by
      rcases mem_insert.mp y with e|e
      · exact (edge m).ne e.symm
      · exact no (mem_singleton.mp e ▸ edge m)
    have jsub := union_subset xf yf
    have yc : Y.card=2 := card_pair tq.symm
    have ic : I.card=2 := by
      change (F\(X∪Y)).card=2
      rw [card_sdiff_of_subset jsub,fc,card_union_of_disjoint apart,yc]
      change 8-((J q).card+2)=2
      rw [four]
    have iso (i) (im : i∈I) (j) (jm : j∈F) (ij : G.Adj i j) : False := by
      obtain ⟨imf,out⟩ := mem_sdiff.mp im
      have iy := fun m => out (mem_union_right X m)
      have iq : i≠q := fun e => iy (mem_insert.mpr (Or.inl e))
      have it' : i≠t := fun e => iy (mem_insert_of_mem (mem_singleton.mpr e))
      rcases ((cover i imf j jm ij).resolve_left iq).resolve_left it' with e|e
      · exact out (mem_union_left Y (hit (e ▸ ij.symm) imf))
      · exact out (mem_union_left Y (sub (hit (e ▸ ij.symm) imf)))
    have indy : Independent G Y := by
      intro i im j jm
      simp only [Y,mem_insert,mem_singleton] at im jm
      rcases im with rfl|rfl <;> rcases jm with rfl|rfl
      all_goals first | exact G.loopless.irrefl _ | exact no | exact fun e => no e.symm
    have yrow (y) (ym : y∈Y) : W y⊆A := by
      rcases mem_insert.mp ym with eq|eq
      · exact eq ▸ qa
      · exact mem_singleton.mp eq ▸ Subset.rfl
    have zeroY := sum_eq_zero (s:=Y) fun y ym => show (mask G B y).card=0 from
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m => disjoint_left.mp sep
        (yrow y ym (hit (edge m) (bs (mem_inter.mp m).2))) (mem_inter.mp m).2)
    have cheapX (x) (xm : x∈X) : (mask G A x).card≤3 := by
      have cap' := card_le_card (show mask G A x⊆A\W q from fun i m => mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        fun k => neighbor_independent G sat.prop q x i (mem_inter.mp xm).1 (mem_inter.mp k).1 (edge m)⟩)
      rwa [card_sdiff_of_subset qa,ac,wq] at cap'
    have zeroBoth := sum_eq_zero (s:=J t) fun x xm => show (mask G A x).card=0 from
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m => disjoint_left.mp sep (mem_inter.mp m).2
        (sharedRow x xm ▸ hit (edge m) (asub (mem_inter.mp m).2)))
    have rest := sum_le_sum (s:=X\J t) fun x xm => cheapX x (mem_sdiff.mp xm).1
    change J t⊆X at sub
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,show X.card=4 from four,two] at rest
    have sumX := sum_union (f:=fun x => (mask G A x).card) (show Disjoint (X\J t) (J t) from sdiff_disjoint)
    rw [sdiff_union_of_subset sub,zeroBoth] at sumX
    let price := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
    let fee (z : V) := min (mask G A z).card (mask G B z).card
    have fees (z) (zm : z∈I) : fee z≤4 ∧ (price≤2 ∨ (price≤4 ∧ fee z≤2)) := by
      have zq : z≠q := fun e => (mem_sdiff.mp zm).2 (mem_union_right X (e ▸ mem_insert_self ..))
      have zf := (mem_sdiff.mp zm).1
      have jz : J z=∅ := eq_empty_iff_forall_notMem.mpr fun j m => iso z zm j (mem_inter.mp m).2 (edge m)
      have zc := widths z zf
      rw [jz,card_empty,add_zero,reg z zf zq] at zc
      have sum := mask_add G z A B sep
      rw [join] at sum
      change (W z).card=_ at sum
      exact ⟨by dsimp [fee]; omega,(root_profile G sat.prop uv du dv A B join sep ia ib (Or.inr ac) edges z zc).2 ac⟩
    have joint : (∑ z∈I,fee z)+price≤10 := by
      by_cases low : price≤2
      · have sum := sum_le_sum (s:=I) fun z zm => (fees z zm).1
        rw [sum_const,Nat.nsmul_eq_mul,ic] at sum
        omega
      · obtain ⟨i,im⟩ := card_pos.mp (show 0<I.card by omega)
        have root := ((fees i im).2.resolve_left low).1
        have sum := sum_le_sum (s:=I) fun z zm => ((fees z zm).2.resolve_left low).2
        rw [sum_const,Nat.nsmul_eq_mul,ic] at sum
        omega
    obtain ⟨c,k⟩ := price_isolates G uv A B X Y join sep jsub apart (free F q) indy iso
    change lossOn G univ c=_+_+2*(_+_+(∑ z∈I,fee z)+price) at k
    rw [independent_zero G A ia,independent_zero G B ib,zeroY] at k
    exact bad ⟨c,by omega⟩

#print axioms adjacent_sevens_six_four_marked_cut_86

/-- In a remaining six-edge obstruction deleting its unique seven leaves
exactly three or four edges, according to its residual degree. -/
theorem adjacent_sevens_six_two_or_three_marked_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ q∈F,G.degree q=7 ∧ (∀ i∈F,i≠q → G.degree i=8) ∧
      let k := (G.neighborFinset q∩F).card
      let e := (G.induce (F.erase q:Set V)).edgeFinset.card
      (F.erase q).card=7 ∧ ((k=2 ∧ e=4) ∨ (k=3 ∧ e=3)) := by
  classical
  intro F size
  obtain ⟨q,qf,dq,reg,seven,shape⟩ := adjacent_sevens_six_delete_marked_86 G sat order mass cap uv du dv bad size
  refine ⟨q,qf,dq,reg,seven,?_⟩
  rcases shape with pair|three|four
  · exact Or.inl pair
  · exact Or.inr three
  · exact False.elim (bad (adjacent_sevens_six_four_marked_cut_86 G sat order mass cap uv du dv size q qf dq four.1))

#print axioms adjacent_sevens_six_two_or_three_marked_86

end Erdos23AdjacentNine
