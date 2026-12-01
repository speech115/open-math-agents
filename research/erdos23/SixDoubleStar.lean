import TwoStars

/-! The adjacent degree-four and degree-three covering centers at zero deficit. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame
  internal_sum volume_union independent_zero loss_by_sides from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem central_fifteen (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∀ i∈F,G.degree i=8) →
    (G.induce (C:Set V)).edgeFinset.card=15 := by
  classical
  intro F C size full
  let N := G.neighborFinset u∪G.neighborFinset v
  let R : Finset V := {u,v}
  obtain ⟨fc,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  have rs : R⊆N := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have sep : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have tot := G.sum_degrees_eq_twice_card_edges
  rw [mass,←sum_add_sum_compl N,←show R∪C=N from union_sdiff_of_subset rs,sum_union sep,show R∪C=N from union_sdiff_of_subset rs] at tot
  have root : (∑ i∈R,G.degree i)=14 := by change (∑ i∈({u,v}:Finset V),G.degree i)=14; rw [sum_pair uv.ne,du,dv]
  have fs := sum_congr (s₁:=F) rfl full
  change (∑ i∈F,G.degree i)=(∑ _i∈F,8) at fs
  rw [sum_const,fc,Nat.nsmul_eq_mul] at fs
  change (∑ i∈R,G.degree i)+(∑ i∈C,G.degree i)+(∑ i∈F,G.degree i)=2*86 at tot
  rw [root,fs] at tot
  have sums := sum_congr (s₁:=F) rfl (fun i im => show (mask G C i).card+(mask G F i).card=8 by
    have k := row i im; change (mask G C i).card+((mask G F i).card+(8-G.degree i))=8 at k
    simpa [full i im] using k)
  have volF := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at volF
  rw [sum_add_distrib,sum_const,fc,Nat.nsmul_eq_mul,volF,size] at sums
  have scan := sum_congr (s₁:=C) rfl (fun i im => central_row G ht uv i im)
  change (∑ i∈C,(1+(mask G C i).card+(mask G F i).card))=∑ i∈C,G.degree i at scan
  have volC := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at volC
  rw [sum_add_distrib,sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul,internal_sum G C F,volC] at scan
  omega

private theorem price_partition {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B X Y : Finset V,A∪B=C → Disjoint A B → X∪Y=F → Disjoint X Y →
    Independent G X → Independent G Y →
    ∃ c : V → Bool,lossOn G univ c =
      (∑ i∈A,(mask G A i).card)+(∑ i∈B,(mask G B i).card)+
      2*((∑ i∈X,(mask G A i).card)+(∑ i∈Y,(mask G B i).card)+
        min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)) := by
  classical
  intro F C A B X Y ab sep xy dis ix iy
  let N := G.neighborFinset u∪G.neighborFinset v
  let R : Finset V := {u,v}
  have rc : R⊆N := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have noC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have noF : Disjoint N F := disjoint_compl_right
  have cf := noF.mono_left (show C⊆N from sdiff_subset)
  have af : A⊆C := ab ▸ subset_union_left
  have bf : B⊆C := ab ▸ subset_union_right
  have xf : X⊆F := xy ▸ subset_union_left
  have yf : Y⊆F := xy ▸ subset_union_right
  have noEdge (r) (rm : r∈R) (i) (im : i∈F) : ¬G.Adj r i := fun h => mem_compl.mp im ((mem_insert.mp rm).elim
    (fun e => mem_union_left _ ((G.mem_neighborFinset _ _).mpr (e ▸ h)))
    (fun e => mem_union_right _ ((G.mem_neighborFinset _ _).mpr ((mem_singleton.mp e) ▸ h))))
  have extend (S : Finset V) (ss : S⊆F) (ind : Independent G S) (r) (rm : r∈R) : Independent G (insert r S) := by
    intro i im j jm ij
    rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with k|k
    · exact ij.ne (h.trans k.symm)
    · exact noEdge r rm j (ss k) (h ▸ ij)
    · exact noEdge r rm i (ss h) (k ▸ ij.symm)
    · exact ind i h j k ij
  have oriented (a b : V) (ar : a∈R) (br : b∈R) (different : a≠b) (pair : ({a,b}:Finset V)=R) :
      ∃ c : V → Bool,lossOn G univ c=(∑ i∈A,(mask G A i).card)+(∑ i∈B,(mask G B i).card)+
        2*((∑ i∈X,(mask G A i).card)+(∑ i∈Y,(mask G B i).card)+((mask G A a).card+(mask G B b).card)) := by
    let P := A∪insert a X
    let Q := B∪insert b Y
    have dx (D S : Finset V) (dc : D⊆C) (sf : S⊆F) (r) (rm : r∈R) : Disjoint D (insert r S) :=
      disjoint_left.mpr fun i im jm => (mem_insert.mp jm).elim (fun e => disjoint_left.mp noC rm (e ▸ dc im))
        (fun sm => disjoint_left.mp cf (dc im) (sf sm))
    have rr : Disjoint (insert a X) (insert b Y) := disjoint_left.mpr fun i im jm => by
      rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with k|k
      · exact different (h.symm.trans k)
      · exact disjoint_left.mp noF (rc ar) (h ▸ yf k)
      · exact disjoint_left.mp noF (rc br) (k ▸ xf h)
      · exact disjoint_left.mp dis h k
    have pq : Disjoint P Q := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep,dx A Y af yf b br⟩,
      disjoint_union_right.mpr ⟨(dx B X bf xf a ar).symm,rr⟩⟩
    have all : P∪Q=univ := by
      have k : (R∪C)∪F=univ := by rw [show R∪C=N from union_sdiff_of_subset rc]; exact union_compl _
      rw [←pair,←ab,←xy] at k
      change (A∪insert a X)∪(B∪insert b Y)=univ
      simpa only [←singleton_union,union_assoc,union_left_comm,union_comm] using k
    have complement : Pᶜ=Q := by
      ext i
      have hit : i∈P∪Q := all.symm ▸ mem_univ _
      simp only [mem_compl]
      exact ⟨fun n => (mem_union.mp hit).resolve_left n, fun h p => disjoint_left.mp pq p h⟩
    have vp := volume_union G A (insert a X) (dx A X af xf a ar)
    have vq := volume_union G B (insert b Y) (dx B Y bf yf b br)
    rw [independent_zero G _ (extend X xf ix a ar),sum_insert (fun h => disjoint_left.mp noF (rc ar) (xf h))] at vp
    rw [independent_zero G _ (extend Y yf iy b br),sum_insert (fun h => disjoint_left.mp noF (rc br) (yf h))] at vq
    refine ⟨fun i => decide (i∈P),?_⟩
    rw [loss_by_sides,complement]
    change (∑ i∈A∪insert a X,_)+(∑ i∈B∪insert b Y,_)=_
    rw [vp,vq]; omega
  have ur : u∈R := mem_insert_self _ _
  have vr : v∈R := mem_insert_of_mem (mem_singleton_self _)
  by_cases h : (mask G A u).card+(mask G B v).card≤(mask G A v).card+(mask G B u).card
  · rw [min_eq_left h]; exact oriented u v ur vr uv.ne rfl
  · rw [min_eq_right (by omega)]
    exact oriented v u vr ur uv.ne.symm (by ext i; simp [R,or_comm])

private theorem root_counts (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) (A B : Finset V)
    (ab : A∪B=(G.neighborFinset u∪G.neighborFinset v)\{u,v}) (sep : Disjoint A B) :
    (mask G A u).card+(mask G A v).card=A.card ∧
    (mask G A u).card+(mask G B u).card=6 ∧ (mask G A v).card+(mask G B v).card=6 := by
  classical
  let C := A∪B
  have which (x) (xm : x∈C) : G.Adj u x ∨ G.Adj v x := by
    change x∈A∪B at xm
    exact (mem_union.mp (mem_sdiff.mp (ab ▸ xm)).1).imp ((G.mem_neighborFinset _ _).mp) ((G.mem_neighborFinset _ _).mp)
  have ar : mask G A u∪mask G A v=A := Subset.antisymm (union_subset inter_subset_right inter_subset_right)
    (fun x xm => (which x (mem_union_left B xm)).elim
      (fun ux => mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ux,xm⟩))
      (fun vx => mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vx,xm⟩)))
  have au := card_union_of_disjoint (mask_disjoint G ht A uv)
  rw [ar] at au
  have six (a b : V) (e : G.Adj a b) (degree : G.degree a=7)
      (eq : A∪B=(G.neighborFinset a∪G.neighborFinset b)\{a,b}) :
      (mask G A a).card+(mask G B a).card=6 := by
    have k := mask_add G a A B sep
    have row : mask G (A∪B) a=(G.neighborFinset a).erase b := by
      ext x; simp only [eq,mask,mem_inter,mem_sdiff,mem_union,mem_insert,mem_singleton,mem_erase]
      have excluded : a∉G.neighborFinset a := by simp
      grind
    rw [row,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),G.card_neighborFinset_eq_degree,degree] at k
    omega
  have us := six u v uv du ab
  have vs := six v u uv.symm dv (by rw [union_comm (G.neighborFinset v),show ({v,u}:Finset V)={u,v} by ext; simp [or_comm]]; exact ab)
  exact ⟨au.symm,us,vs⟩

private theorem cap_root_row (ht : G.CliqueFree 3) {u v : V} {A B S : Finset V}
    (ab : A∪B=(G.neighborFinset u∪G.neighborFinset v)\{u,v})
    (sub : S⊆A∪B) {i : V} (im : i∈A∪B)
    (hu : (mask G S u).card≤3) (hv : (mask G S v).card≤3) : (mask G S i).card≤3 := by
  classical
  have which (x) (xm : x∈A∪B) := (mem_union.mp (mem_sdiff.mp (ab ▸ xm)).1).imp
    ((G.mem_neighborFinset _ _).mp) ((G.mem_neighborFinset _ _).mp)
  have go (r l : V) (ri : G.Adj r i) (split : ∀ x∈S,G.Adj r x ∨ G.Adj l x) :
      mask G S i⊆mask G S l := fun j jm => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((split j (mem_inter.mp jm).2).resolve_left (fun rj => neighbor_independent G ht r i j
          ((G.mem_neighborFinset _ _).mpr ri) ((G.mem_neighborFinset _ _).mpr rj) ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))), (mem_inter.mp jm).2⟩
  rcases which i im with h|h
  · exact (card_le_card (go u v h (fun x xm => which x (sub xm)))).trans hv
  · exact (card_le_card (go v u h (fun x xm => (which x (sub xm)).symm))).trans hu

-- If the roots already cost five and an isolate costs four, at most thirteen
-- central edges cross A,B. This also works with a single internal central edge.
private theorem save_edge (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) (A B : Finset V)
    (ab : A∪B=(G.neighborFinset u∪G.neighborFinset v)\{u,v}) (sep : Disjoint A B)
    (ac : A.card=5) (bc : B.card=7) (cross : 14≤∑ i∈B,(mask G A i).card)
    (z : V) (eight : (mask G (A∪B) z).card=8) :
    min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
      +min (mask G A z).card (mask G B z).card≤8 := by
  classical
  obtain ⟨au,us,vs⟩ := root_counts G ht uv du dv A B ab sep
  rw [ac] at au
  have zs := mask_add G z A B sep
  rw [eight] at zs
  by_contra! high
  have za : (mask G A z).card=4 := by omega
  have zb : (mask G B z).card=4 := by omega
  have upper (i) (im : i∈B) : (mask G A i).card≤3 :=
    cap_root_row G ht ab subset_union_left (mem_union_right A im) (by omega) (by omega)
  let T := mask G B z
  have sub : T⊆B := inter_subset_right
  have low (i) (im : i∈T) : (mask G A i).card≤1 := by
    have inc : mask G A i⊆A\mask G A z := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun m =>
      neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp m).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    have k := card_le_card inc
    rw [card_sdiff_of_subset (show mask G A z⊆A from inter_subset_right),ac,za] at k
    exact k
  have lo := sum_le_sum (s:=T) low
  have hi := sum_le_sum (s:=B\T) (fun i im => upper i (mem_sdiff.mp im).1)
  change T.card=4 at zb
  rw [sum_const,zb,Nat.nsmul_eq_mul] at lo
  rw [sum_const,card_sdiff_of_subset sub,bc,zb,Nat.nsmul_eq_mul] at hi
  have total := sum_union (f:=fun i => (mask G A i).card) (show Disjoint (B\T) T from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at total
  omega

-- Color each residual isolate on the side containing fewer of its neighbors.
private theorem price_isolates {u v : V} (uv : G.Adj u v) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B X Y : Finset V,A∪B=C → Disjoint A B → X∪Y⊆F → Disjoint X Y →
    Independent G X → Independent G Y →
    let I := F\(X∪Y)
    (∀ i∈I,∀ j∈F,¬G.Adj i j) →
    ∃ c : V → Bool,lossOn G univ c =
      (∑ i∈A,(mask G A i).card)+(∑ i∈B,(mask G B i).card)+
      2*((∑ i∈X,(mask G A i).card)+(∑ i∈Y,(mask G B i).card)+
        (∑ i∈I,min (mask G A i).card (mask G B i).card)+
        min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)) := by
  classical
  intro F C A B X Y ab sep sub dis ix iy I iso
  let a (i : V) := (mask G A i).card
  let b (i : V) := (mask G B i).card
  let L := I.filter (fun i => a i≤b i)
  let M := I\L
  have ls : L⊆I := filter_subset ..
  have ms : M⊆I := sdiff_subset
  have isub : I⊆F := sdiff_subset
  have lm : Disjoint L M := disjoint_left.mpr fun _ l m => (mem_sdiff.mp m).2 l
  have sumI := sum_union (f:=fun i => min (a i) (b i)) lm
  rw [show L∪M=I from union_sdiff_of_subset ls] at sumI
  have low : (∑ i∈L,min (a i) (b i))=∑ i∈L,a i := sum_congr rfl fun i im => min_eq_left (mem_filter.mp im).2
  have high : (∑ i∈M,min (a i) (b i))=∑ i∈M,b i := sum_congr rfl fun i im => min_eq_right (by
    by_contra! le; exact (mem_sdiff.mp im).2 (mem_filter.mpr ⟨ms im,le.le⟩))
  rw [low,high] at sumI
  have outside : Disjoint (X∪Y) I := sdiff_disjoint.symm
  have indifferent (S T : Finset V) (sf : S⊆F) (ti : T⊆I) (free : Independent G S) : Independent G (S∪T) := by
    intro i im j jm ij
    rcases mem_union.mp im with h|h <;> rcases mem_union.mp jm with k|k
    · exact free i h j k ij
    · exact iso j (ti k) i (sf h) ij.symm
    · exact iso i (ti h) j (sf k) ij
    · exact iso i (ti h) j (isub (ti k)) ij
  have together : (X∪L)∪(Y∪M)=F := by
    have h := union_sdiff_of_subset sub
    change (X∪Y)∪I=F at h
    rw [←show L∪M=I from union_sdiff_of_subset ls] at h
    convert h using 1
    ac_rfl
  have apart := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dis,outside.mono subset_union_left ms⟩,
    disjoint_union_right.mpr ⟨(outside.mono subset_union_right ls).symm,lm⟩⟩
  obtain ⟨c,h⟩ := price_partition G uv A B (X∪L) (Y∪M) ab sep together apart
    (indifferent X L (subset_union_left.trans sub) ls ix) (indifferent Y M (subset_union_right.trans sub) ms iy)
  rw [sum_union (outside.mono subset_union_left ls),sum_union (outside.mono subset_union_right ms)] at h
  refine ⟨c,?_⟩
  change (∑ i∈I,min (mask G A i).card (mask G B i).card)=
    (∑ i∈L,(mask G A i).card)+(∑ i∈M,(mask G B i).card) at sumI
  rw [sumI]
  omega

/-- A residual double star with six edges at deficit zero admits a cut losing
at most seventeen undirected edges in the full graph. -/
theorem adjacent_sevens_six_full_double_star_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∀ s∈F,∀ t∈F,G.Adj s t → (J s).card=3 → (J t).card=4 →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F J size df s sf t tf st ds dt cov
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  let A := W s
  let B := C\A
  let X := J s
  let Y := J t
  let I := F\(X∪Y)
  have ⟨fc,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  have full (i) (im : i∈F) : G.degree i=8 := by have h := (sum_eq_zero_iff.mp df) i im; have := cap i; omega
  have rows (i) (im : i∈F) : (W i).card+(J i).card=8 := by
    have k := row i im; change (W i).card+((J i).card+(8-G.degree i))=8 at k
    simpa only [full i im,Nat.sub_self,add_zero] using k
  have iaW (h) : Independent G (W h) := fun i im j jm => neighbor_independent G ht h i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have iaJ (h) : Independent G (J h) := fun i im j jm => neighbor_independent G ht h i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have ac : A.card=5 := by have := rows s sf; change (W s).card=5; omega
  have subA : A⊆C := inter_subset_right
  have bc : B.card=7 := by change (C\A).card=7; rw [card_sdiff_of_subset subA,cc,ac]
  have join : A∪B=C := union_sdiff_of_subset subA
  have ab : Disjoint A B := sdiff_disjoint.symm
  have xy : Disjoint X Y := mask_disjoint G ht F st
  have sub : X∪Y⊆F := union_subset inter_subset_right inter_subset_right
  have xc : X.card=3 := ds
  have yc : Y.card=4 := dt
  have isoCount : I.card=1 := by change (F\(X∪Y)).card=1; rw [card_sdiff_of_subset sub,fc,card_union_of_disjoint xy,xc,yc]
  have sy : s∈Y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sf⟩
  have tx : t∈X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tf⟩
  have isolated (i) (im : i∈I) (j) (jm : j∈F) : ¬G.Adj i j := by
    intro ij
    obtain ⟨if',off⟩ := mem_sdiff.mp im
    have is' : i≠s := fun e => off (mem_union_right _ (e ▸ sy))
    have it : i≠t := fun e => off (mem_union_left _ (e ▸ tx))
    rcases ((cov i if' j jm ij).resolve_left is').resolve_left it with e|e
    · exact off (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ ij.symm),if'⟩))
    · exact off (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ ij.symm),if'⟩))
  obtain ⟨h,hm,nt⟩ := Finset.exists_mem_ne (s:=X) (by omega) t
  have sh := (G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1
  have hf := (mem_inter.mp hm).2
  have jh : J h={s} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sh.symm,sf⟩))
    intro j jm
    have hj := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    rcases ((cov h hf j (mem_inter.mp jm).2 hj).resolve_left sh.ne.symm).resolve_left nt with e|e
    · exact mem_singleton.mpr e
    · exact False.elim (disjoint_left.mp xy hm (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ hj.symm),hf⟩))
  have wb : W h=B := by
    apply eq_of_subset_of_card_le (fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun a =>
      disjoint_left.mp (mask_disjoint G ht C sh) a im⟩)
    change B.card≤(W h).card
    have k := rows h hf; rw [jh,card_singleton] at k; omega
  have ib : Independent G B := wb ▸ iaW h
  have cross := volume_union G A B ab
  rw [independent_zero G A (iaW s),independent_zero G B ib,join] at cross
  have vol := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  rw [central_fifteen G ht order mass cap uv du dv size full] at vol
  have many : 14≤∑ i∈B,(mask G A i).card := by omega
  have wt : (W t).card=4 := by have := rows t tf; omega
  have inc : W t⊆B := fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun a => disjoint_left.mp (mask_disjoint G ht C st) a im⟩
  have lo (i) (im : i∈Y) : (mask G B i).card≤3 := by
    have sub' : mask G B i⊆B\W t := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun w =>
      neighbor_independent G ht t i j (mem_inter.mp im).1 (mem_inter.mp w).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    have k := card_le_card sub'; rw [card_sdiff_of_subset inc,bc,wt] at k; exact k
  have zeroS : (mask G B s).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
    (mem_sdiff.mp (mem_inter.mp jm).2).2 (mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_sdiff.mp (mem_inter.mp jm).2).1⟩))
  have left := sum_eq_zero (s:=X) (fun i im => show (mask G A i).card=0 from card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun j jm => neighbor_independent G ht s i j (mem_inter.mp im).1
      (mem_inter.mp (mem_inter.mp jm).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)))
  have right := sum_le_sum (s:=Y.erase s) (fun i im => lo i (mem_erase.mp im).2)
  rw [sum_const,card_erase_of_mem sy,yc,Nat.nsmul_eq_mul] at right
  have rem := sum_erase_add (s:=Y) (fun i => (mask G B i).card) sy
  rw [zeroS] at rem
  obtain ⟨z,one⟩ := card_eq_one.mp isoCount
  have zm : z∈I := one.symm ▸ mem_singleton_self z
  have jz : J z=∅ := eq_empty_iff_forall_notMem.mpr fun i im =>
    isolated z zm i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
  have eight := rows z (mem_sdiff.mp zm).1
  rw [jz,card_empty,add_zero] at eight
  have saved := save_edge G ht uv du dv A B join ab ac bc many z (by rwa [join])
  obtain ⟨c,k⟩ := price_isolates G uv A B X Y join ab sub xy (iaJ s) (iaJ t) isolated
  change lossOn G univ c=_+_+2*(_+_+(∑ i∈I,min (mask G A i).card (mask G B i).card)+_) at k
  rw [independent_zero G A (iaW s),independent_zero G B ib,left,one,sum_singleton] at k
  exact ⟨c,by omega⟩

#print axioms adjacent_sevens_six_full_double_star_cut_86

theorem adjacent_sevens_six_full_biclique_86 (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=0 →
    ∃ A⊆F,∃ B⊆F,Disjoint A B ∧ A.card=2 ∧ B.card=3 ∧ (F\(A∪B)).card=3 ∧
      ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B) := by
  classical
  intro F size df
  let J := mask G F
  obtain ⟨s,sf,t,tf,ne,shape,cover⟩ := adjacent_sevens_six_full_last_two_86 G ht order mass cap uv du dv bad size df
  obtain ⟨st,ds,eq⟩ : ¬G.Adj s t ∧ (J s).card=3 ∧ J s=J t := by
    rcases shape with h|⟨st,ds,dt⟩
    · exact h
    · exfalso
      apply bad (adjacent_sevens_six_full_double_star_cut_86 G ht order mass cap uv du dv size df t tf s sf st.symm dt ds ?_)
      intro i im j jm ij
      have := cover i im j jm ij
      tauto
  let A : Finset V := {s,t}
  have asub : A⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have bsub : J s⊆F := inter_subset_right
  have ac : A.card=2 := card_pair ne
  have apart : Disjoint A (J s) := by
    apply Finset.disjoint_left.mpr; intro x am bm
    have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
    rcases mem_insert.mp am with e|e
    · exact sx.ne e.symm
    · exact st ((mem_singleton.mp e) ▸ sx)
  have fc : F.card=8 := (residual_edge_frame G ht order cap uv du dv).1
  change (J s).card=3 at ds
  refine ⟨A,asub,J s,bsub,apart,ac,ds,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset asub bsub),card_union_of_disjoint apart,fc,ac,ds]
  have row (i) (im : i∈A) : J i=J s := by
    rcases mem_insert.mp im with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  intro i im j jm
  constructor
  · intro ij
    have a : j∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jm⟩
    have b : i∈J j := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,im⟩
    have h : i∈A ∨ j∈A := by
      simpa only [A,mem_insert,mem_singleton,or_assoc] using cover i im j jm ij
    exact h.elim (fun m => Or.inl ⟨m,row i m ▸ a⟩) (fun m => Or.inr ⟨m,row j m ▸ b⟩)
  · rintro (⟨am,bm⟩|⟨am,bm⟩)
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp ((row i am).symm ▸ bm : j∈J i)).1
    · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp ((row j am).symm ▸ bm : i∈J j)).1).symm


#print axioms adjacent_sevens_six_full_biclique_86

private theorem six_root_price (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) (A B : Finset V)
    (ab : A∪B=(G.neighborFinset u∪G.neighborFinset v)\{u,v}) (sep : Disjoint A B)
    (ac : A.card=6) (bc : B.card=6) (cross : 14≤∑ i∈B,(mask G A i).card)
    (z : V) (eight : (mask G (A∪B) z).card=8) :
    min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)≤4 := by
  classical
  obtain ⟨au,us,vs⟩ := root_counts G ht uv du dv A B ab sep
  rw [ac] at au
  by_contra! high
  have rowsA (i) (im : i∈B) : (mask G A i).card≤3 := cap_root_row G ht ab subset_union_left (mem_union_right A im) (by omega) (by omega)
  have rowsB (i) (im : i∈A) : (mask G B i).card≤3 := cap_root_row G ht ab subset_union_right (mem_union_left B im) (by omega) (by omega)
  let D := mask G B z
  let E := A\mask G A z
  have ds : D⊆B := inter_subset_right
  have es : E⊆A := sdiff_subset
  have tally := mask_add G z A B sep
  rw [eight] at tally
  have drow (i) (im : i∈D) : mask G A i=mask G E i := by
    apply Subset.antisymm _ (fun j jm => mem_inter.mpr ⟨(mem_inter.mp jm).1,es (mem_inter.mp jm).2⟩)
    intro j jm
    exact mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun m =>
      neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp m).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩⟩
  have h := sum_congr (s₁:=D) rfl (fun i im => congrArg Finset.card (drow i im))
  rw [internal_sum G D E] at h
  have boundD := sum_le_sum (s:=E) (fun i im => (card_le_card (show mask G D i⊆mask G B i from fun j jm => mem_inter.mpr ⟨(mem_inter.mp jm).1,ds (mem_inter.mp jm).2⟩)).trans (rowsB i (es im)))
  have boundOther := sum_le_sum (s:=B\D) (fun i im => rowsA i (mem_sdiff.mp im).1)
  rw [sum_const,Nat.nsmul_eq_mul] at boundD boundOther
  have cardE : E.card=6-(mask G A z).card := by change (A\mask G A z).card=_; rw [card_sdiff_of_subset (show mask G A z⊆A from inter_subset_right),ac]
  rw [cardE] at boundD; rw [card_sdiff_of_subset ds,bc] at boundOther
  have total := sum_union (f:=fun i => (mask G A i).card) (show Disjoint (B\D) D from sdiff_disjoint)
  rw [sdiff_union_of_subset ds] at total
  have aBound := (card_le_card (show mask G A z⊆A from inter_subset_right)).trans_eq ac
  have bBound := (card_le_card ds).trans_eq bc
  change 8=(mask G A z).card+D.card at tally
  omega

-- A 5+7 or 6+6 central split with at most one internal edge, separating the
-- central neighborhoods of the two residual parts, colors the whole graph.
private theorem biclique_split (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    15≤(G.induce (C:Set V)).edgeFinset.card →
    ∀ A B X Y : Finset V,A∪B=C → Disjoint A B → (A.card=5 ∨ A.card=6) →
    (∑ i∈A,(mask G A i).card)+(∑ i∈B,(mask G B i).card)≤2 →
    X∪Y⊆F → Disjoint X Y → Independent G X → Independent G Y →
    (∀ i∈X,mask G C i⊆B) → (∀ i∈Y,mask G C i⊆A) →
    let I := F\(X∪Y)
    I.card=3 → (∀ i∈I,∀ j∈F,¬G.Adj i j) → (∃ z∈I,G.degree z=8) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F C central A B X Y ab sep ac cost sub dis ix iy xb ya I ic iso non
  have frame := residual_edge_frame G ht order cap uv du dv
  have cc : C.card=12 := frame.2.1
  have cards := card_union_of_disjoint sep
  rw [ab,cc] at cards
  have vol := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  have total := volume_union G A B sep
  rw [ab,vol] at total
  have many : 14≤∑ i∈B,(mask G A i).card := by omega
  have width (i) (im : i∈I) : (mask G (A∪B) i).card=G.degree i := by
    have row := frame.2.2.2.1 i (mem_sdiff.mp im).1
    have clearRow : mask G F i=∅ := eq_empty_iff_forall_notMem.mpr (fun j jm =>
      iso i im j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
    change (mask G C i).card+((mask G F i).card+(8-G.degree i))=8 at row
    rw [clearRow,card_empty,zero_add] at row
    rw [ab]; have := cap i; omega
  let price := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
  let fee (i : V) := min (mask G A i).card (mask G B i).card
  have four (i) (im : i∈I) : fee i≤4 := by have k := mask_add G i A B sep; rw [width i im] at k; have := cap i; dsimp [fee]; omega
  obtain ⟨z,zi,dz⟩ := non
  have bound : price+(∑ i∈I,fee i)≤16 := by
    by_cases low : price≤4
    · have k := sum_le_sum (s:=I) four; rw [sum_const,ic,Nat.nsmul_eq_mul] at k; omega
    · rcases ac with a|a
      · have save (i) (im : i∈I) : fee i≤3 := by
          by_cases hi : G.degree i=8
          · have k := save_edge G ht uv du dv A B ab sep a (by omega) many i ((width i im).trans hi)
            change price+fee i≤8 at k
            omega
          · have k := mask_add G i A B sep
            rw [width i im] at k
            have := cap i
            dsimp [fee]
            omega
        have each := sum_le_sum (s:=I) save
        obtain ⟨au,us,vs⟩ := root_counts G ht uv du dv A B ab sep
        rw [a] at au
        have five : price≤5 := by dsimp [price]; omega
        rw [sum_const,ic,Nat.nsmul_eq_mul] at each; omega
      · exact False.elim (low (six_root_price G ht uv du dv A B ab sep a (by omega) many z ((width z zi).trans dz)))
  have zero (D E Z : Finset V) (dc : D⊆C) (de : Disjoint D E) (inE : ∀ i∈Z,mask G C i⊆E) :
      (∑ i∈Z,(mask G D i).card)=0 := sum_eq_zero fun i im => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
        disjoint_left.mp de (mem_inter.mp jm).2 (inE i im (mem_inter.mpr ⟨(mem_inter.mp jm).1,dc (mem_inter.mp jm).2⟩)))
  obtain ⟨c,k⟩ := price_isolates G uv A B X Y ab sep sub dis ix iy iso
  rw [zero A B X (ab ▸ subset_union_left) sep xb,zero B A Y (ab ▸ subset_union_right) sep.symm ya] at k
  change lossOn G univ c=_+_+2*(0+0+(∑ i∈I,fee i)+price) at k
  exact ⟨c,by omega⟩

-- A union of independent n-sets spanning n+1 vertices contains at most one
-- edge. Choose one constituent and the vertex x it omits. Every edge meets
-- x, and a second constituent containing x excludes at most one neighbor.
private theorem class_volume (S : Finset V) (W : V → Finset V) (n : ℕ)
    (non : S.Nonempty) (width : ∀ i∈S,(W i).card=n) (free : ∀ i∈S,Independent G (W i)) :
    let U := S.biUnion W
    (U.card=n → (∑ i∈U,(mask G U i).card)=0) ∧
    (U.card=n+1 → (∑ i∈U,(mask G U i).card)≤2) := by
  classical
  intro U
  obtain ⟨w,wm⟩ := non
  have sub (i) (im : i∈S) : W i⊆U := fun j jm => mem_biUnion.mpr ⟨i,im,jm⟩
  constructor
  · intro uc
    have eq : W w=U := eq_of_subset_of_card_le (sub w wm) (by rw [uc,width w wm])
    exact independent_zero G U (eq ▸ free w wm)
  · intro uc
    have one : (U\W w).card=1 := by rw [card_sdiff_of_subset (sub w wm),uc,width w wm]; omega
    obtain ⟨x,miss⟩ := card_eq_one.mp one
    have xu := (mem_sdiff.mp (miss.symm ▸ mem_singleton_self x)).1
    obtain ⟨v,vm,xv⟩ := mem_biUnion.mp (show x∈S.biUnion W from xu)
    have row : mask G (W w) x⊆U\W v := fun j jm => mem_sdiff.mpr ⟨sub w wm (mem_inter.mp jm).2,
      fun jv => free v vm x xv j jv ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
    have bound := card_le_card row
    rw [card_sdiff_of_subset (sub v vm),uc,width v vm] at bound
    have dis : Disjoint (W w) {x} := miss ▸ (show Disjoint (W w) (U\W w) from sdiff_disjoint.symm)
    have join : W w∪{x}=U := miss ▸ union_sdiff_of_subset (sub w wm)
    have vol := volume_union G (W w) {x} dis
    have single : Independent G {x} := fun i im j jm => by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
    rw [join,independent_zero G _ (free w wm),independent_zero G _ single,sum_singleton] at vol
    omega

open private biclique_row from BicliqueIsolates

set_option maxHeartbeats 1100000 in
private theorem biclique_twin_classes (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    15≤(G.induce (C:Set V)).edgeFinset.card →
    ∀ X⊆F,∀ Y⊆F,Disjoint X Y → X.card=2 → Y.card=3 → (F\(X∪Y)).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈X ∧ j∈Y) ∨ (j∈X ∧ i∈Y)) →
    (∀ i∈X∪Y,G.degree i=8) → (∃ z∈F\(X∪Y),G.degree z=8) →
    let A := X.biUnion (fun i => G.neighborFinset i∩C)
    let B := Y.biUnion (fun i => G.neighborFinset i∩C)
    A.card=5 ∧ B.card=6 ∧ Disjoint A B ∧
    (∀ i∈X,G.neighborFinset i=A∪Y) ∧ (∀ i∈Y,G.neighborFinset i=B∪X) ∧
    ∃ h : V,C\(A∪B)={h} ∧ 2≤(G.neighborFinset h∩A).card ∧ 2≤(G.neighborFinset h∩B).card := by
  classical
  intro F C central X xf Y yf dis xc yc ic shape full non A B
  let W := mask G C
  have frame := residual_edge_frame G ht order cap uv du dv
  have cc : C.card=12 := frame.2.1
  obtain ⟨rowX,rowY,rowI⟩ := biclique_row G xf yf dis shape
  have widths (i) (im : i∈X∪Y) : (W i).card+(mask G F i).card=8 := by
    have h := frame.2.2.2.1 i ((union_subset xf yf) im)
    change (W i).card+((mask G F i).card+(8-G.degree i))=8 at h
    simpa [full i im] using h
  have five (i) (im : i∈X) : (W i).card=5 := by have h := widths i (mem_union_left Y im); rw [rowX i im,yc] at h; omega
  have six (i) (im : i∈Y) : (W i).card=6 := by have h := widths i (mem_union_right X im); rw [rowY i im,xc] at h; omega
  have iw (i) : Independent G (W i) := fun j jm k km => neighbor_independent G ht i j k (mem_inter.mp jm).1 (mem_inter.mp km).1
  have inA (i) (im : i∈X) : W i⊆A := fun j jm => mem_biUnion.mpr ⟨i,im,jm⟩
  have inB (i) (im : i∈Y) : W i⊆B := fun j jm => mem_biUnion.mpr ⟨i,im,jm⟩
  have as' : A⊆C := by intro j jm; obtain ⟨i,_,w⟩ := mem_biUnion.mp jm; exact (mem_inter.mp w).2
  have bs' : B⊆C := by intro j jm; obtain ⟨i,_,w⟩ := mem_biUnion.mp jm; exact (mem_inter.mp w).2
  have sep : Disjoint A B := disjoint_left.mpr fun j a b => by
    obtain ⟨i,im,ij⟩ := mem_biUnion.mp a
    obtain ⟨k,km,kj⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (mask_disjoint G ht C ((shape i (xf im) k (yf km)).mpr (Or.inl ⟨im,km⟩))) ij kj
  have ix : Independent G X := fun i im j jm h => ((shape i (xf im) j (xf jm)).mp h).elim
    (fun p => disjoint_left.mp dis jm p.2) (fun p => disjoint_left.mp dis im p.2)
  have iy : Independent G Y := fun i im j jm h => ((shape i (yf im) j (yf jm)).mp h).elim
    (fun p => disjoint_left.mp dis p.1 im) (fun p => disjoint_left.mp dis p.1 jm)
  have iso (i) (im : i∈F\(Y∪X)) (j) (jm : j∈F) : ¬G.Adj i j := by
    have cmp : F\(Y∪X)=F\(X∪Y) := by rw [union_comm Y X]
    have eq := rowI i (cmp ▸ im)
    intro ij
    have m : j∈mask G F i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jm⟩
    simp [eq] at m
  have ic' : (F\(Y∪X)).card=3 := by rwa [union_comm Y X]
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<Y.card by omega)
  have la := (card_le_card (inA x xm)); rw [five x xm] at la
  have lb := (card_le_card (inB y ym)); rw [six y ym] at lb
  have total := card_le_card (union_subset as' bs')
  rw [card_union_of_disjoint sep,cc] at total
  have va := class_volume G X W 5 ⟨x,xm⟩ five (fun i _ => iw i)
  have vb := class_volume G Y W 6 ⟨y,ym⟩ six (fun i _ => iw i)
  change (A.card=5 → (∑ i∈A,(mask G A i).card)=0) ∧
    (A.card=6 → (∑ i∈A,(mask G A i).card)≤2) at va
  change (B.card=6 → (∑ i∈B,(mask G B i).card)=0) ∧
    (B.card=7 → (∑ i∈B,(mask G B i).card)≤2) at vb
  have finish (P Q : Finset V) (all : P∪Q=C) (apart : Disjoint P Q) (pc : P.card=5 ∨ P.card=6)
      (cost : (∑ i∈P,(mask G P i).card)+(∑ i∈Q,(mask G Q i).card)≤2) (a : A⊆P) (b : B⊆Q) : False :=
    bad (biclique_split G ht order cap uv du dv central P Q Y X all apart pc cost (union_subset yf xf) dis.symm iy ix
      (fun i im => (inB i im).trans b) (fun i im => (inA i im).trans a) ic' iso (by rwa [union_comm Y X]))
  have small : A.card+B.card<12 := by
    by_contra! big
    have eq : A∪B=C := eq_of_subset_of_card_le (union_subset as' bs') (by rw [card_union_of_disjoint sep,cc]; omega)
    apply finish A B eq sep (by omega) _ (Subset.rfl) (Subset.rfl)
    rcases (show A.card=5 ∨ A.card=6 by omega) with h|h
    · have := va.1 h; have := vb.2 (by omega); omega
    · have := va.2 h; have := vb.1 (by omega); omega
  have ac : A.card=5 := by omega
  have bc : B.card=6 := by omega
  have a0 := va.1 ac
  have b0 := vb.1 bc
  have twX (i) (im : i∈X) : G.neighborFinset i=A∪Y := by
    have eq : W i=A := eq_of_subset_of_card_le (inA i im) (by rw [ac,five i im])
    have p := frame.2.2.1 i (xf im); change W i∪mask G F i=G.neighborFinset i at p
    rwa [eq,rowX i im,eq_comm] at p
  have twY (i) (im : i∈Y) : G.neighborFinset i=B∪X := by
    have eq : W i=B := eq_of_subset_of_card_le (inB i im) (by rw [bc,six i im])
    have p := frame.2.2.1 i (yf im); change W i∪mask G F i=G.neighborFinset i at p
    rwa [eq,rowY i im,eq_comm] at p
  have one : (C\(A∪B)).card=1 := by rw [card_sdiff_of_subset (union_subset as' bs'),card_union_of_disjoint sep,cc,ac,bc]
  obtain ⟨h,miss⟩ := card_eq_one.mp one
  have apart : Disjoint (A∪B) {h} := miss ▸ (show Disjoint (A∪B) (C\(A∪B)) from sdiff_disjoint.symm)
  have aH := apart.mono_left (show A⊆A∪B from subset_union_left)
  have bH := apart.mono_left (show B⊆A∪B from subset_union_right)
  have all : (A∪B)∪{h}=C := miss ▸ union_sdiff_of_subset (union_subset as' bs')
  have single : Independent G {h} := fun i im j jm => by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have vh (T : Finset V) (d : Disjoint T {h}) (z : (∑ i∈T,(mask G T i).card)=0) :
      (∑ i∈T∪{h},(mask G (T∪{h}) i).card)=2*(mask G T h).card := by
    have p := volume_union G T {h} d
    simpa only [z,independent_zero G _ single,sum_singleton,zero_add] using p
  refine ⟨ac,bc,sep,twX,twY,h,miss,?_,?_⟩
  · by_contra! low
    apply finish (A∪{h}) B (by rw [union_right_comm]; exact all) (disjoint_union_left.mpr ⟨sep,bH.symm⟩)
      (Or.inr (by rw [card_union_of_disjoint aH,card_singleton,ac])) _ subset_union_left Subset.rfl
    rw [vh A aH a0,b0]; change (G.neighborFinset h∩A).card<2 at low
    change 2*(G.neighborFinset h∩A).card+0≤2; omega
  · by_contra! low
    apply finish A (B∪{h}) (by rw [←union_assoc]; exact all) (disjoint_union_right.mpr ⟨sep,aH⟩)
      (Or.inl ac) _ Subset.rfl subset_union_left
    rw [a0,vh B bH b0]; change (G.neighborFinset h∩B).card<2 at low
    change 0+2*(G.neighborFinset h∩B).card≤2; omega

/-- In any surviving zero-deficit biclique, both parts are ambient twin
classes. Exactly one central vertex misses both parts, and this vertex
has at least two neighbors in each of the two central neighborhoods. -/
theorem adjacent_sevens_six_full_twin_classes_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∀ X⊆F,∀ Y⊆F,Disjoint X Y → X.card=2 → Y.card=3 → (F\(X∪Y)).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈X ∧ j∈Y) ∨ (j∈X ∧ i∈Y)) →
    let A := X.biUnion (fun i => G.neighborFinset i∩C)
    let B := Y.biUnion (fun i => G.neighborFinset i∩C)
    A.card=5 ∧ B.card=6 ∧ Disjoint A B ∧
    (∀ i∈X,G.neighborFinset i=A∪Y) ∧ (∀ i∈Y,G.neighborFinset i=B∪X) ∧
    ∃ h : V,C\(A∪B)={h} ∧ 2≤(G.neighborFinset h∩A).card ∧ 2≤(G.neighborFinset h∩B).card := by
  classical
  intro F C size df X xf Y yf dis xc yc ic shape
  have full (i) (im : i∈F) : G.degree i=8 := by have := (sum_eq_zero_iff.mp df) i im; have := cap i; omega
  obtain ⟨z,zi⟩ := card_pos.mp (show 0<(F\(X∪Y)).card by omega)
  exact biclique_twin_classes G ht order cap uv du dv bad (central_fifteen G ht order mass cap uv du dv size full).ge
    X xf Y yf dis xc yc ic shape (fun i im => full i ((union_subset xf yf) im)) ⟨z,zi,full z (mem_sdiff.mp zi).1⟩

#print axioms adjacent_sevens_six_full_twin_classes_86

end Erdos23AdjacentNine
