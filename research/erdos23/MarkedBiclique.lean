import ThreeMarked

/-! The complete bipartite residual component with a marked vertex
on its side of size two. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine

-- Two opposite rectangles are available for cross edges. An independent
-- eight-set removes the product of its two cell sizes in each rectangle.
private def allowed (a i j k : ℕ) : Bool :=
  let b := 6-a
  let l := 8-(i+j+k)
  !(decide (i≤a ∧ j≤b ∧ k≤b ∧ l≤a ∧ i+j+k≤8 ∧
    14+i*l+j*k≤a*a+b*b)) ||
    decide (min (a+a) (b+b)≤2 ∨ (min (a+a) (b+b)≤4 ∧ min (i+j) (k+l)≤3))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ a i j k : Fin 7,allowed a.val i.val j.val k.val=true := by decide +kernel

private theorem count_cells {a b c d i j k l : ℕ}
    (sizes : a+b=6 ∧ a+c=6 ∧ b+d=6) (bounds : i≤a ∧ j≤b ∧ k≤c ∧ l≤d)
    (total : i+j+k+l=8) (cross : 14+i*l+j*k≤a*d+b*c) :
    min (a+d) (b+c)≤2 ∨ (min (a+d) (b+c)≤4 ∧ min (i+j) (k+l)≤3) := by
  have cb : c=b := by omega
  subst c
  have da : d=a := by omega
  subst d
  have h := table ⟨a,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  change allowed a i j k=true at h
  simpa [allowed,show 6-a=b by omega,show 8-(i+j+k)=l by omega,bounds.1,bounds.2.1,
    bounds.2.2.1,bounds.2.2.2,show i+j+k≤8 by omega,cross] using h

open scoped Classical
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame independent_zero
  volume_union FiveHighParts.induced_volume from AdjacentNine
open private root_sides cell_capacity from BicliqueRoot
open private price_isolates from SixDoubleStar
open private neighborhood_antichain from BicliqueIsolates
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Only U and D must be independent. Edges internal to A or B do not
-- contribute to the lower bound of fourteen A-to-B edges.
private theorem cross_profile {C U D A B T : Finset V}
    (ud : U∪D=C) (ds : Disjoint U D) (uc : U.card=6) (dc : D.card=6)
    (iu : Independent G U) (id' : Independent G D)
    (ab : A∪B=C) (apart : Disjoint A B) (ac : A.card=6)
    (cross : 14≤∑ x∈B,(mask G A x).card) (ts : T⊆C) (tc : T.card=8) (it : Independent G T) :
    let price := min ((A∩U).card+(B∩D).card) ((A∩D).card+(B∩U).card)
    price≤2 ∨ (price≤4 ∧ min (A∩T).card (B∩T).card≤3) := by
  classical
  have halves (P : Finset V) (ps : P⊆C) : P∩U∪P∩D=P := by rw [←inter_union_distrib_left,ud,inter_eq_left.mpr ps]
  have column (P : Finset V) (ps : P⊆C) : A∩P∪B∩P=P := by rw [←union_inter_distrib_right,ab,inter_eq_right.mpr ps]
  have colU := column U (ud ▸ subset_union_left)
  have colD := column D (ud ▸ subset_union_right)
  have rowA := halves A (ab ▸ subset_union_left)
  have rowB := halves B (ab ▸ subset_union_right)
  have across (P : Finset V) : Disjoint (P∩U) (P∩D) := ds.mono inter_subset_right inter_subset_right
  have down (P : Finset V) : Disjoint (A∩P) (B∩P) := apart.mono inter_subset_left inter_subset_left
  have opp (P Q : Finset V) (join : P∪Q=C) (ip : Independent G P) (x) (xm : x∈B∩P) :
      mask G A x⊆mask G (A∩Q) x := by
    intro y ym
    obtain ⟨yn,ya⟩ := mem_inter.mp ym
    have m : y∈C := ab ▸ mem_union_left B ya
    have yq := (mem_union.mp (join.symm ▸ m)).resolve_left fun yp => ip x (mem_inter.mp xm).2 y yp ((G.mem_neighborFinset _ _).mp yn)
    exact mem_inter.mpr ⟨yn,mem_inter.mpr ⟨ya,yq⟩⟩
  have su := sum_le_sum (s:=B∩U) fun x xm => card_le_card (opp U D ud iu x xm)
  have sd := sum_le_sum (s:=B∩D) fun x xm => card_le_card (opp D U (union_comm D U ▸ ud) id' x xm)
  have both := sum_union (f:=fun x => (mask G A x).card) (across B)
  rw [rowB] at both
  have left := cell_capacity G (B∩U) (A∩D) T it
  have right := cell_capacity G (B∩D) (A∩U) T it
  rw [Nat.mul_comm ((B∩U)∩T).card,Nat.mul_comm (B∩U).card] at left
  rw [Nat.mul_comm ((B∩D)∩T).card,Nat.mul_comm (B∩D).card] at right
  have part (P Q : Finset V) (s : Disjoint P Q) : (P∩T).card+(Q∩T).card=((P∪Q)∩T).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (s.mono inter_subset_left inter_subset_left)]
  have hA := part _ _ (across A)
  have hB := part _ _ (across B)
  have all' := part _ _ apart
  rw [rowA] at hA
  rw [rowB] at hB
  rw [ab,inter_eq_right.mpr ts,tc] at all'
  have cells (P : Finset V) : (P∩T).card≤P.card := card_le_card inter_subset_left
  have sizes : (A∩U).card+(A∩D).card=6 ∧ (A∩U).card+(B∩U).card=6 ∧ (A∩D).card+(B∩D).card=6 := by
    rw [←card_union_of_disjoint (across A),←card_union_of_disjoint (down U),←card_union_of_disjoint (down D),rowA,colU,colD,uc,dc,ac]
    simp
  have h := count_cells sizes ⟨cells _,cells _,cells _,cells _⟩ (by omega) (by omega)
  rwa [hA,hB] at h

private theorem root_cross_price (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) :
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B : Finset V,A∪B=C → Disjoint A B → A.card=6 → (14≤∑ x∈B,(mask G A x).card) →
    ∀ z : V,(mask G C z).card=8 →
    let p := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
    p≤2 ∨ (p≤4 ∧ min (mask G A z).card (mask G B z).card≤3) := by
  classical
  intro C A B join sep ac cross z tc
  obtain ⟨split,apart,uc,dc,iu,id'⟩ := root_sides G ht uv du dv
  let T := mask G C z
  have it : Independent G T := fun i im j jm => neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have h := cross_profile G split apart uc dc iu id' join sep ac cross (show T⊆C from inter_subset_right) tc it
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
  have asub : A⊆C := join ▸ subset_union_left
  have bc : B⊆C := join ▸ subset_union_right
  simpa only [eqR A asub u v vc',eqR A asub v u uc',eqR B bc u v vc',eqR B bc v u uc',eqT A asub,eqT B bc] using h

set_option maxHeartbeats 1200000 in
/-- A marked seven with three common residual neighbors with a second
center gives a cut losing at most seventeen edges. -/
theorem adjacent_sevens_six_marked_biclique_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (J q).card=3 →
    ∀ t∈F,t≠q → J q=J t → ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F J size q qf dq three t tf tq equal
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  obtain ⟨edges,⟨r,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have qr : q=r := by by_contra ne; have := reg q qf ne; omega
  subst r
  have dt := reg t tf tq
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change C.card=12 at cc
  change F.card=8 at fc
  have widths (i) (im : i∈F) : (W i).card+(J i).card=G.degree i := by
    have h := row i im
    change (W i).card+((J i).card+(8-G.degree i))=8 at h
    have := cap i
    omega
  have free (P : Finset V) (i : V) : Independent G (mask G P i) := fun x xm y ym =>
    neighbor_independent G sat.prop i x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have edge {i j : V} (m : j∈J i) : G.Adj i j := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have hit {i j : V} (e : G.Adj i j) (jm : j∈F) : j∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩
  obtain ⟨s,_,_,cover,_⟩ := adjacent_sevens_six_three_shapes_86 G sat order mass cap uv du dv bad size q qf dq three
  obtain ⟨h,hm,hs⟩ := exists_mem_ne (s:=J q) (by omega) s
  have ht := edge (equal ▸ hm : h∈J t)
  have ts := (((cover t tf h (mem_inter.mp hm).2 ht).resolve_left tq).resolve_right
    (not_or.mpr ⟨(edge hm).ne.symm,hs⟩))
  subst s
  let X := J q
  let Y : Finset V := {q,t}
  let I := F\(X∪Y)
  have xs : X⊆F := inter_subset_right
  have ys : Y⊆F := insert_subset qf (singleton_subset_iff.mpr tf)
  have qt : ¬G.Adj q t := fun e => (edge (equal ▸ hit e tf : t∈J t)).ne rfl
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x xm ym
    rcases mem_insert.mp ym with e|m
    · exact (edge xm).ne e.symm
    · exact qt (mem_singleton.mp m ▸ edge xm)
  have iy : Independent G Y := by
    intro i im j jm ij
    have i' : i=q ∨ i=t := by simpa [Y] using im
    have j' : j=q ∨ j=t := by simpa [Y] using jm
    rcases i' with rfl|rfl <;> rcases j' with rfl|rfl
    · exact ij.ne rfl
    · exact qt ij
    · exact qt ij.symm
    · exact ij.ne rfl
  have ic : I.card=3 := by
    change (F\(X∪Y)).card=3
    rw [card_sdiff_of_subset (union_subset xs ys),fc,card_union_of_disjoint dis,show X.card=3 from three,
      show Y.card=2 from card_pair tq.symm]
  have ix : Independent G X := free F q
  have jx (x) (m : x∈X) : J x=Y := by
    have qx := edge m
    have tx := edge (equal ▸ m : x∈J t)
    apply Subset.antisymm _ (insert_subset (hit qx.symm qf) (singleton_subset_iff.mpr (hit tx.symm tf)))
    intro j jm
    have k := ((cover x (xs m) j (mem_inter.mp jm).2 (edge jm)).resolve_left qx.ne.symm).resolve_left tx.ne.symm
    simpa [Y] using k
  have outside (i) (im : i∈I) : i≠q ∧ i≠t := by
    have y : i∉Y := fun m => (mem_sdiff.mp im).2 (mem_union_right X m)
    simpa [Y] using y
  have iso (i) (im : i∈I) (j) (jf : j∈F) (e : G.Adj i j) : False := by
    have ⟨iq,it⟩ := outside i im
    have xf := (mem_sdiff.mp im).1
    have off : i∉J q := fun m => (mem_sdiff.mp im).2 (mem_union_left Y m)
    rcases ((cover i xf j jf e).resolve_left iq).resolve_left it with rfl|rfl
    · exact off (hit e.symm xf)
    · exact off (equal.symm ▸ hit e.symm xf)
  have wi (i) (im : i∈I) : (W i).card=8 := by
    have zero : J i=∅ := eq_empty_iff_forall_notMem.mpr fun j m => iso i im j (mem_inter.mp m).2 (edge m)
    have eq := widths i (mem_sdiff.mp im).1
    simpa [zero,reg i (mem_sdiff.mp im).1 (outside i im).1] using eq
  have wq : (W q).card=4 := by have := widths q qf; omega
  have wt : (W t).card=5 := by have eq := widths t tf; rw [←equal] at eq; omega
  have wx (x) (m : x∈X) : (W x).card=6 := by
    have eq := widths x (xs m)
    rw [jx x m,show Y.card=2 from card_pair tq.symm,reg x (xs m) (edge m).ne.symm] at eq
    omega
  let A := W q∪W t
  let B := C\A
  have asub : A⊆C := union_subset inter_subset_right inter_subset_right
  have bs : B⊆C := sdiff_subset
  have join : A∪B=C := union_sdiff_of_subset asub
  have sep : Disjoint A B := sdiff_disjoint.symm
  have xb (x) (m : x∈X) : W x⊆B := by
    intro i im
    refine mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun a => ?_⟩
    exact (mem_union.mp a).elim (fun b => disjoint_left.mp (mask_disjoint G sat.prop C (edge m)) b im)
      (fun b => disjoint_left.mp (mask_disjoint G sat.prop C (edge (equal ▸ m : x∈J t))) b im)
  have no : ¬W q⊆W t := by
    intro incl
    have hq := parts q qf
    have ht' := parts t tf
    change W q∪J q=G.neighborFinset q at hq
    change W t∪J t=G.neighborFinset t at ht'
    have all' := neighborhood_antichain G sat (hq ▸ ht' ▸ union_subset_union incl equal.le)
    have k := congrArg Finset.card all'
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dq,dt] at k
    contradiction
  have tsub : W t⊆A := subset_union_right
  have qsub : W q⊆A := subset_union_left
  have lower : 6≤A.card := by
    by_contra! small
    have eq := eq_of_subset_of_card_le tsub (by omega)
    exact no (eq.symm ▸ qsub)
  have htB := card_le_card (xb h hm)
  rw [wx h hm] at htB
  have count := card_sdiff_of_subset asub
  change B.card=C.card-A.card at count
  have ac : A.card=6 := by omega
  have bc : B.card=6 := by omega
  have ib : Independent G B := (eq_of_subset_of_card_le (xb h hm) (by rw [bc,wx h hm])) ▸ free C h
  -- Only the vertex outside W(t) can meet an internal edge of A.
  have extra : (A\W t).card=1 := by rw [card_sdiff_of_subset tsub,ac,wt]
  obtain ⟨e,he⟩ := card_eq_one.mp extra
  have em : e∈A\W t := he.symm ▸ mem_singleton_self _
  obtain ⟨ea,et⟩ := mem_sdiff.mp em
  have eqm : e∈W q := (mem_union.mp ea).resolve_right et
  have sub : mask G (W t) e⊆A\W q := by
    intro j jm
    exact mem_sdiff.mpr ⟨tsub (mem_inter.mp jm).2,fun jq => free C q e eqm j jq ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have small := card_le_card sub
  rw [card_sdiff_of_subset qsub,ac,wq] at small
  have ajoin : W t∪{e}=A := he ▸ union_sdiff_of_subset tsub
  have ie : Independent G {e} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  have av := volume_union G (W t) {e} (disjoint_singleton_right.mpr et)
  rw [ajoin,independent_zero G _ (free C t),independent_zero G _ ie,sum_singleton] at av
  have avol : (∑ i∈A,(mask G A i).card)≤4 := by omega
  have vol := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  have total := volume_union G A B sep
  rw [join,vol,edges,independent_zero G B ib] at total
  have cross : 14≤∑ x∈B,(mask G A x).card := by omega
  let price := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
  let fee (i : V) := min (mask G A i).card (mask G B i).card
  have charge (i) (im : i∈I) : price≤2 ∨ (price≤4 ∧ fee i≤3) :=
    root_cross_price G sat.prop uv du dv A B join sep ac cross i (wi i im)
  have fees (n : ℕ) (each : ∀ i∈I,fee i≤n) : (∑ i∈I,fee i)≤3*n := by
    have hle := sum_le_sum each
    simpa only [sum_const,ic,Nat.nsmul_eq_mul] using hle
  have budget : (∑ i∈I,fee i)+price≤14 := by
    by_cases p : price≤2
    · have bound := fees 4 fun i im => by
        have k := mask_add G i A B sep
        rw [join,wi i im] at k
        dsimp [fee]; omega
      omega
    · obtain ⟨z,zm⟩ := card_pos.mp (by omega : 0<I.card)
      have bound := fees 3 fun i im => ((charge i im).resolve_left p).2
      have := ((charge z zm).resolve_left p).1
      omega
  have ya (i) (im : i∈Y) : W i⊆A := by
    rcases mem_insert.mp im with e|m
    · exact e ▸ qsub
    · exact mem_singleton.mp m ▸ tsub
  have zero (D E Z : Finset V) (dc : D⊆C) (de : Disjoint D E) (inE : ∀ i∈Z,W i⊆E) :
      (∑ i∈Z,(mask G D i).card)=0 := sum_eq_zero fun i im => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
        disjoint_left.mp de (mem_inter.mp jm).2 (inE i im (mem_inter.mpr ⟨(mem_inter.mp jm).1,dc (mem_inter.mp jm).2⟩)))
  obtain ⟨c,k⟩ := price_isolates G uv A B X Y join sep (union_subset xs ys) dis ix iy iso
  rw [zero A B X asub sep xb,zero B A Y bs sep.symm ya,independent_zero G B ib] at k
  change lossOn G univ c=_+0+2*(0+0+(∑ i∈I,fee i)+price) at k
  exact bad ⟨c,by omega⟩

#print axioms adjacent_sevens_six_marked_biclique_cut_86

/-- In the three-neighbor case, a putative counterexample must have an
adjacent double star with one isolate and two ambient twin leaves. -/
theorem adjacent_sevens_six_three_double_star_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ q∈F,G.degree q=7 → (J q).card=3 →
    ∃ t∈F.erase q,G.degree t=8 ∧
      (∀ x∈F,∀ y∈F,G.Adj x y → x=q ∨ x=t ∨ y=q ∨ y=t) ∧
      G.Adj q t ∧ (J t).card=4 ∧ (F\(J q∪J t)).card=1 ∧
      ∃ a∈(J q).erase t,∃ b∈(J q).erase t,a≠b ∧ G.neighborFinset a=G.neighborFinset b := by
  classical
  intro F J size q qf dq three
  obtain ⟨t,tm,dt,cover,shape⟩ := adjacent_sevens_six_three_shapes_86 G sat order mass cap uv du dv bad size q qf dq three
  exact ⟨t,tm,dt,cover,shape.resolve_right fun h => bad
    (adjacent_sevens_six_marked_biclique_cut_86 G sat order mass cap uv du dv size q qf dq three
      t (mem_erase.mp tm).2 (mem_erase.mp tm).1 h.2.1)⟩

#print axioms adjacent_sevens_six_three_double_star_86

end Erdos23AdjacentNine
