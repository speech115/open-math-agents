import SixFork

/-! Six residual edges covered by two nonadjacent three-valent centers. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add mask_disjoint mono Independent neighbor_independent
  residual_edge_frame volume_union independent_zero loss_on_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem block_loss (A B X Y : Finset V) (ax : Disjoint A X) (by' : Disjoint B Y)
    (sep : Disjoint (A∪X) (B∪Y)) (ia : Independent G A) (ib : Independent G B)
    (ix : Independent G X) (iy : Independent G Y) :
    ∃ c : V → Bool,lossOn G ((A∪X)∪(B∪Y)) c =
      2*((∑ i∈X,(mask G A i).card)+(∑ i∈Y,(mask G B i).card)) := by
  classical
  let P := A∪X
  let Q := B∪Y
  let c (i : V) := decide (i∈P)
  have cp (i) (im : i∈P) : c i=true := by simp [c,im]
  have cq (i) (im : i∈Q) : c i=false := by
    have off : i∉P := fun p => disjoint_left.mp sep p im
    simp [c,off]
  have uniform (S : Finset V) (b : Bool) (all : ∀ i∈S,c i=b) :
      lossOn G S c=∑ i∈S,(mask G S i).card := by
    apply sum_congr rfl
    intro i im
    have row : S.filter (G.Adj i)=mask G S i := by ext; simp [mask,and_comm]
    simp only [mono,all i im]
    calc
      _ = ∑ j∈S,if G.Adj i j then (1:ℕ) else 0 := sum_congr rfl fun j jm => by simp [all j jm]
      _ = _ := by simp [sum_boole,row]
  have cross (i) (im : i∈Q) : (∑ j∈P,mono G c i j)=0 :=
    sum_eq_zero fun j jm => by simp [mono,cp j jm,cq i im]
  have eq := loss_on_union G P Q sep c
  rw [uniform P true cp,uniform Q false cq,sum_eq_zero cross] at eq
  have vp := volume_union G A X ax
  have vq := volume_union G B Y by'
  rw [independent_zero G A ia,independent_zero G X ix] at vp
  rw [independent_zero G B ib,independent_zero G Y iy] at vq
  change (∑ i∈P,(mask G P i).card)=_ at vp
  change (∑ i∈Q,(mask G Q i).card)=_ at vq
  refine ⟨c,?_⟩
  change lossOn G (P∪Q) c=_
  omega

-- Pick the root with at most two neighbors in the central five-set A.
-- It costs at most two in that color. The other root costs at most three.
private theorem extend_stars (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B X Y : Finset V,A∪B=C → A.card=5 → B.card=7 → Disjoint A B →
    X⊆F → Y⊆F → Disjoint X Y →
    Independent G A → Independent G B → Independent G X → Independent G Y →
    ∀ r : ℕ,X.card+Y.card+r=8 →
    ∃ c : V → Bool,lossOn G univ c≤2*((∑ i∈X,(mask G A i).card)+(∑ i∈Y,(mask G B i).card)+4*r+5) := by
  classical
  intro F C A B X Y join ac bc ab xs ys xy ia ib ix iy r sizes
  have as' : A⊆C := join ▸ subset_union_left
  have bs' : B⊆C := join ▸ subset_union_right
  have cf : Disjoint C F := disjoint_left.mpr fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1
  have split := card_le_card (show mask G A u∪mask G A v⊆A from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G ht A uv),ac] at split
  have choose : ∃ a b : V,(a=u ∧ b=v ∨ a=v ∧ b=u) ∧ (mask G A a).card≤2 := by
    by_cases k : (mask G A u).card≤2
    · exact ⟨u,v,Or.inl ⟨rfl,rfl⟩,k⟩
    · exact ⟨v,u,Or.inr ⟨rfl,rfl⟩,by omega⟩
  obtain ⟨a,b,root,cheap⟩ := choose
  have aroot : a=u ∨ a=v := root.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1)
  have broot : b=u ∨ b=v := root.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)
  have ba : b≠a := by rcases root with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact uv.ne | exact uv.ne.symm
  have db : G.degree b=7 := broot.elim (fun h => h ▸ du) (fun h => h ▸ dv)
  have outC {w} (wr : w=u ∨ w=v) : w∉C := fun m => (mem_sdiff.mp m).2 (by simpa only [mem_insert,mem_singleton] using wr)
  have outF {w} (wr : w=u ∨ w=v) : w∉F := by
    rcases wr with h|h
    · exact fun m => mem_compl.mp m (mem_union_right _ ((G.mem_neighborFinset _ _).mpr (h ▸ uv.symm)))
    · exact fun m => mem_compl.mp m (mem_union_left _ ((G.mem_neighborFinset _ _).mpr (h ▸ uv)))
  have notAdj (i) (im : i∈X) : ¬G.Adj a i := fun e => mem_compl.mp (xs im) (aroot.elim
    (fun h => mem_union_left _ ((G.mem_neighborFinset _ _).mpr (h ▸ e))) (fun h => mem_union_right _ ((G.mem_neighborFinset _ _).mpr (h ▸ e))))
  have ai : a∉X := fun m => outF aroot (xs m)
  have iax : Independent G (insert a X) := by
    intro i im j jm ij
    rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with k|k
    · exact ij.ne (h.trans k.symm)
    · exact notAdj j k (h ▸ ij)
    · exact notAdj i h (k ▸ ij.symm)
    · exact ix i h j k ij
  have separate (S : Finset V) (sc : S⊆C) : Disjoint S (insert a X) := disjoint_left.mpr fun i im m =>
    (mem_insert.mp m).elim (fun e => outC aroot (e ▸ sc im)) (fun x => disjoint_left.mp cf (sc im) (xs x))
  have ay : Disjoint (insert a X) Y := disjoint_left.mpr fun _ m ym => (mem_insert.mp m).elim
    (fun e => outF aroot (e ▸ ys ym)) (fun xm => disjoint_left.mp xy xm ym)
  have ax := separate A as'
  have by' := cf.mono bs' ys
  have sep := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ab,cf.mono as' ys⟩,
    disjoint_union_right.mpr ⟨(separate B bs').symm,ay⟩⟩
  obtain ⟨c,eq⟩ := block_loss G A B (insert a X) Y ax by' sep ia ib iax iy
  rw [sum_insert ai] at eq
  let T := (A∪insert a X)∪(B∪Y)
  have tc : T.card+r=21 := by
    change ((A∪insert a X)∪(B∪Y)).card+r=21
    rw [card_union_of_disjoint sep,card_union_of_disjoint ax,card_union_of_disjoint by',card_insert_of_notMem ai,ac,bc]
    omega
  have bm : b∈Tᶜ := mem_compl.mpr fun m => (mem_union.mp m).elim
    (fun h => (mem_union.mp h).elim (fun h => outC broot (as' h)) (fun h => (mem_insert.mp h).elim ba (fun h => outF broot (xs h))))
    (fun h => (mem_union.mp h).elim (fun h => outC broot (bs' h)) (fun h => outF broot (ys h)))
  let fee (i : V) := 2*(G.degree i/2)
  have extra := sum_le_sum (s:=Tᶜ.erase b) (fun i _ => show fee i≤8 by have := cap i; dsimp [fee]; omega)
  rw [sum_const,card_erase_of_mem bm,card_compl,order,Nat.nsmul_eq_mul] at extra
  have rest := sum_erase_add (s:=Tᶜ) fee bm
  have cost : fee b=6 := by simp [fee,db]
  obtain ⟨d,h⟩ := extend_cut G T Tᶜ c disjoint_compl_right
  rw [union_compl] at h
  change lossOn G univ d≤lossOn G T c+∑ i∈Tᶜ,fee i at h
  change lossOn G T c=_ at eq
  exact ⟨d,by omega⟩

set_option maxHeartbeats 1100000 in
/-- With two nonadjacent three-valent centers and fewer than three shared
neighbors, at most 17, 12, or 15 edges suffice for overlaps 0, 1, or 2. -/
theorem adjacent_sevens_distinct_three_stars_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (∑ i∈F,(8-G.degree i))=0 →
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (J s).card=3 → (J t).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
    let r := (J s∩J t).card
    r≤2 → ∃ c : V → Bool,lossOn G univ c≤2*(if r=0 then 17 else if r=1 then 12 else 15) := by
  classical
  intro F J df s sf t tf ne st ds dt cov r small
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
  have rows (i) (im : i∈F) : (W i).card+(J i).card=8 := by
    have h := row i im; change (W i).card+((J i).card+(8-G.degree i))=8 at h
    have f := (sum_eq_zero_iff.mp df) i im
    simpa only [f,add_zero] using h
  have ac : A.card=5 := by have h := rows s sf; change (W s).card=5; omega
  have tc : (W t).card=5 := by have h := rows t tf; omega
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
    have h := rows z zf; rw [jz,card_singleton] at h; omega
  have ib : Independent G B := zw ▸ iw z
  let k := (mask G B t).card
  have kt := mask_add G t A B ab
  rw [join] at kt
  change (W t).card=(mask G A t).card+k at kt
  have ka : (A\W t).card=k := by
    have h := card_sdiff_add_card_inter A (W t)
    have eq : A∩W t=mask G A t := by ext i; simp only [W,mask,mem_inter]; grind
    rw [eq,ac] at h; omega
  have kb : (B\W t).card+k=7 := by
    have h := card_sdiff_add_card_inter B (W t)
    have eq : B∩W t=mask G B t := by ext i; simp only [W,mask,mem_inter]; grind
    rwa [eq,bc] at h
  have dense (hr : 0<r) : k≤1 := by
    obtain ⟨q,qq⟩ := card_pos.mp (show 0<(L∩J t).card from hr)
    obtain ⟨ql,qt⟩ := mem_inter.mp qq
    have sq := sj q ql
    have tq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qt).1
    have jf := card_le_card (other q (ls ql) sq.ne.symm tq.ne.symm)
    change (J q).card≤({s,t}:Finset V).card at jf
    rw [card_pair ne] at jf
    have dq := rows q (ls ql)
    have sub : W q⊆B\W t := fun i h => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp h).2,
      fun am => disjoint_left.mp (mask_disjoint G ht C sq) am h⟩,fun tm' => disjoint_left.mp (mask_disjoint G ht C tq) tm' h⟩
    have := card_le_card sub; omega
  have zero (i) (im : i∈L) : (mask G A i).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
    ind s i (mem_inter.mp im).1 j (mem_inter.mp (mem_inter.mp jm).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
  have zeroL := sum_eq_zero zero
  have zeroS : (mask G B s).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm =>
    (mem_sdiff.mp (mem_inter.mp jm).2).2 (mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_sdiff.mp (mem_inter.mp jm).2).1⟩))
  have avoid (T : Finset V) (sub : T⊆C) (i) (im : i∈M) : mask G T i⊆T\W t := fun j jm =>
    mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun hit => ind t i (mem_inter.mp (mem_sdiff.mp im).1).1 j (mem_inter.mp hit).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
  have capA := sum_le_sum (s:=M) (fun i im => (card_le_card (avoid A as' i im)).trans_eq ka)
  rw [sum_const,Nat.nsmul_eq_mul] at capA
  by_cases flip : r=0 ∧ 4≤k
  · obtain ⟨empty,high⟩ := flip
    have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (L∩J t).card=0 from empty))
    have ix : Independent G (insert t L) := by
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
    have capB := sum_le_sum (s:=M) (fun i im => card_le_card (avoid B bs' i im))
    rw [sum_const,Nat.nsmul_eq_mul,show M.card=3 by omega] at capB
    rw [sum_insert tl,sum_insert sm,zeroL,zeroS,empty] at h
    refine ⟨c,?_⟩
    rw [if_pos empty]
    omega
  · have count : (L∪M).card+R.card+r=8 := by
      change (L∪M).card+({s,t}:Finset V).card+r=8
      rw [card_union_of_disjoint lm,card_pair ne]; omega
    obtain ⟨c,h⟩ := extend_stars G ht order cap uv du dv A B (L∪M) R join ac bc ab (union_subset ls ms) roots
      (disjoint_union_left.mpr ⟨lsR,msR⟩) (iw s) ib iLeaves iR r count
    change lossOn G univ c≤2*((∑ i∈L∪M,(mask G A i).card)+(∑ i∈({s,t}:Finset V),(mask G B i).card)+4*r+5) at h
    rw [sum_union lm,zeroL,sum_pair ne,zeroS] at h
    change lossOn G univ c≤2*((0+_)+(0+k)+4*r+5) at h
    refine ⟨c,?_⟩
    by_cases empty : r=0
    · have high : k≤3 := by omega
      rw [show M.card=3 by omega] at capA
      rw [if_pos empty]; omega
    · have low := dense (by omega)
      have prod := Nat.mul_le_mul_left M.card low
      by_cases one : r=1
      · rw [if_neg empty,if_pos one]; omega
      · rw [if_neg empty,if_neg one]; omega

#print axioms adjacent_sevens_distinct_three_stars_cut_86

/-- With six residual edges and zero deficit, only the adjacent double star
and the complete bipartite graph K₂,₃ with three isolated vertices can remain. -/
theorem adjacent_sevens_six_full_last_two_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∃ s∈F,∃ t∈F,s≠t ∧
      ((¬G.Adj s t ∧ (J s).card=3 ∧ J s=J t) ∨
       (G.Adj s t ∧ (J s).card=4 ∧ (J t).card=3)) ∧
      ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F J size df
  obtain ⟨s,sf,t,tf,ne,shape,cover⟩ := adjacent_sevens_six_full_centers_left_86 G ht order mass cap uv du dv bad size df
  refine ⟨s,sf,t,tf,ne,?_,cover⟩
  rcases shape with ⟨st,ds,dt⟩|adj
  · change (J s).card=3 at ds; change (J t).card=3 at dt
    let r := (J s∩J t).card
    have big : 3≤r := by
      by_contra! small
      obtain ⟨c,h⟩ := adjacent_sevens_distinct_three_stars_cut_86 G ht order cap uv du dv df s sf t tf ne st ds dt cover (Nat.le_of_lt_succ small)
      change lossOn G univ c≤2*(if r=0 then 17 else if r=1 then 12 else 15) at h
      exact bad ⟨c,by split at h <;> (try split at h) <;> omega⟩
    have left : J s∩J t=J s := eq_of_subset_of_card_le inter_subset_left (ds ▸ big)
    have right : J s∩J t=J t := eq_of_subset_of_card_le inter_subset_right (dt ▸ big)
    exact Or.inl ⟨st,ds,left.symm.trans right⟩
  · exact Or.inr adj

#print axioms adjacent_sevens_six_full_last_two_86
end Erdos23AdjacentNine
