import FourStar

/-! A star centre and a residual isolate cannot share neighbours on both
root sides in a counterexample. The remaining attachments of the four
leaves would form thirteen edges in a four-by-four bipartite graph. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.StarShared
open private mask mask_add mask_disjoint internal_sum neighbor_independent from AdjacentNine
open private HubStar.root_sizes from HubStar
open private FourStar.common_price from FourStar
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Thirteen edges leave no empty row or column. If all edge endpoints
-- have degree sum at least seven, every degree is at least three.
-- A row of degree three then forces its three columns to be full.
private theorem thirteen (L C : Finset V) (lc : L.card=4) (cc : C.card=4)
    (total : (∑ i∈L,(mask G C i).card)=13)
    (cost : ∀ i∈L,∀ j∈C,G.Adj i j → 7≤(mask G C i).card+(mask G L j).card) : False := by
  classical
  have other := (internal_sum G L C).symm.trans total
  have pos (S T : Finset V) (sc : S.card=4) (tc : T.card=4) (sum : (∑ i∈S,(mask G T i).card)=13)
      (x : V) (xm : x∈S) : (mask G T x).Nonempty := by
    have bound := sum_le_sum (s:=S.erase x) (g:=fun _ => 4)
      (fun i _ => (card_le_card (show mask G T i⊆T from inter_subset_right)).trans_eq tc)
    rw [sum_const,card_erase_of_mem xm,sc,Nat.nsmul_eq_mul] at bound
    have split := sum_erase_add (s:=S) (fun i => (mask G T i).card) xm
    exact card_pos.mp (by omega)
  have col (j) (jm : j∈C) : 3≤(mask G L j).card := by
    obtain ⟨i,im⟩ := pos C L cc lc other j jm
    have c := cost i (mem_inter.mp im).2 j jm ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm
    have lim := (card_le_card (show mask G C i⊆C from inter_subset_right)).trans_eq cc
    omega
  obtain ⟨i,im,low⟩ : ∃ i∈L,(mask G C i).card<4 := by
    by_contra! full
    have b := sum_le_sum (f:=fun _ => 4) full
    rw [sum_const,lc,Nat.nsmul_eq_mul,total] at b
    omega
  obtain ⟨j,jm⟩ := pos L C lc cc total i im
  have c := cost i im j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
  have lim := (card_le_card (show mask G L j⊆L from inter_subset_right)).trans_eq lc
  have three : (mask G C i).card=3 := by omega
  let T := mask G C i
  have sub : T⊆C := inter_subset_right
  have high (y) (ym : y∈T) : (mask G L y).card=4 := by
    have h := cost i im y (sub ym) ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have b := (card_le_card (show mask G L y⊆L from inter_subset_right)).trans_eq lc
    omega
  have sum := sum_sdiff sub (f:=fun y => (mask G L y).card)
  have t : (∑ y∈T,(mask G L y).card)=12 := by
    rw [sum_congr rfl high,sum_const,show T.card=3 from three]; decide
  have last := sum_le_sum (s:=C\T) (f:=fun _ => 3) (fun y ym => col y (mem_sdiff.mp ym).1)
  rw [sum_const,card_sdiff_of_subset sub,cc,show T.card=3 from three,Nat.nsmul_eq_mul] at last
  rw [t,other] at sum
  omega

omit [Fintype V] in
private theorem drop_center {N R L : Finset V} {z w : V} (cover : insert z (insert w L)=R)
    (no : z∉N) : N∩R=(if w∈N then insert w (N∩L) else N∩L) := by
  classical
  subst R
  ext t
  by_cases wz : w∈N
  · simp only [if_pos wz,mem_inter,mem_insert]
    constructor
    · rintro ⟨tn,tz|tw|tl⟩
      · exact (no (tz ▸ tn)).elim
      · exact Or.inl tw
      · exact Or.inr ⟨tn,tl⟩
    · rintro (rfl|⟨tn,tl⟩)
      · exact ⟨wz,Or.inr (Or.inl rfl)⟩
      · exact ⟨tn,Or.inr (Or.inr tl)⟩
  · simp only [if_neg wz,mem_inter,mem_insert]
    constructor
    · rintro ⟨tn,tz|tw|tl⟩
      · exact (no (tz ▸ tn)).elim
      · exact (wz (tw ▸ tn)).elim
      · exact ⟨tn,tl⟩
    · exact fun h => ⟨h.1,Or.inr (Or.inr h.2)⟩

set_option maxHeartbeats 600000 in
private theorem oriented (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let D := ∑ i∈R,(8-G.degree i)
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R,(mask G R z).card=4 → ∀ w∈R,mask G R w=∅ →
    (mask G A z∩mask G A w).Nonempty → (mask G B z).card=3 →
    (mask G B w).card+D=6 → 8-G.degree w=D → False := by
  classical
  intro A B R D six four z zr deg4 w wr iso near far breadth debt
  obtain ⟨p,pm⟩ := near
  obtain ⟨pz,pw⟩ := mem_inter.mp pm
  have pa := (mem_inter.mp pz).2
  have zp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pz).1
  have wp := (G.mem_neighborFinset _ _).mp (mem_inter.mp pw).1
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := by simpa [A] using du
  have bc : B.card=8 := by simpa [B] using dv
  have account (x : V) : (mask G A x).card+(mask G B x).card+(mask G R x).card=G.degree x := by
    have h := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at h
    simpa [mask] using h.symm
  have empty_side (r x : V) (m : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y m (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  let L := mask G R z
  have lc : L.card=4 := deg4
  have zw : z≠w := fun e => by subst w; rw [iso,card_empty] at deg4; omega
  have nz : z∉L := fun m => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have nw : w∉L := fun m => notMem_empty z (iso ▸ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,zr⟩ : z∈mask G R w))
  have cover : insert z (insert w L)=R := by
    apply eq_of_subset_of_card_le (show insert z (insert w L)⊆R from insert_subset zr (insert_subset wr inter_subset_right))
    rw [card_insert_of_notMem (show z∉insert w L by simp [zw,nz]),card_insert_of_notMem nw,six,lc]
  have only (x) (zx : G.Adj z x) : mask G R x⊆{z,w} := by
    intro y ym
    rcases mem_insert.mp (cover.symm ▸ (mem_inter.mp ym).2 : y∈insert z (insert w L)) with eq|m
    · simp [eq]
    rcases mem_insert.mp m with eq|l
    · simp [eq]
    exact (Finset.disjoint_left.mp (mask_disjoint G sat.prop R zx) l ym).elim
  have pc := account p
  rw [empty_side u p pa,card_empty,zero_add] at pc
  have price := (FourStar.common_price G sat.prop cap B R bc.le z w p zp wp pc
    ((card_le_card (only p zp)).trans_eq (card_pair zw))).1
  let d (x : V) := 8-G.degree x
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have allD : (∑ i,d i)=4 := by dsimp only [d]; omega
  have spent : 4≤d p+d w := by dsimp only [d]; omega
  have pr : p∉R := fun m => mem_compl.mp m (mem_union_left B pa)
  have pwne : p≠w := fun e => pr (e ▸ wr)
  have full (x) (xp : x≠p) (xw : x≠w) : G.degree x=8 := by
    have h := sum_le_sum_of_subset (f:=d) (subset_univ (insert x ({p,w}:Finset V)))
    rw [sum_insert (show x∉({p,w}:Finset V) by simp [xp,xw]),sum_pair pwne,allD] at h
    have lim := cap x
    change 8-G.degree x+(d p+d w)≤4 at h
    omega
  have blue (x) (xm : x∈B) : G.degree x=8 := full x
    (fun eq => Finset.disjoint_left.mp sep pa (eq ▸ xm)) (fun eq => mem_compl.mp wr (mem_union_right A (eq ▸ xm)))
  have bparts (x) (xm : x∈B) : (mask G A x).card+(mask G R x).card=8 := by
    have h := account x
    rwa [empty_side v x xm,card_empty,add_zero,blue x xm] at h
  have miss (x) (xm : x∈B) : (A\G.neighborFinset x).card=(mask G R x).card := by
    have h := card_sdiff_add_card_inter A (G.neighborFinset x)
    rw [inter_comm,ac] at h
    have k := bparts x xm
    change _+(mask G A x).card=8 at h
    omega
  have holes := SixFringe.root_pair_accounting G sat.prop cap uv.symm
  dsimp only at holes
  rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at holes
  change (∑ x∈B,(A\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=B.card*A.card+8*R.card at holes
  rw [sum_congr rfl miss,internal_sum G B R,mass,four,bc,ac,six,←cover] at holes
  rw [sum_insert (show z∉insert w L by simp [zw,nz]),sum_insert nw,far] at holes
  have leafsum : (∑ i∈L,(mask G B i).card)=13 := by omega
  let Q := mask G B z
  let C := B\insert u Q
  have ub : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have uq : u∉Q := fun m => mem_compl.mp zr (mem_union_left B
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm))
  have cc : C.card=4 := by
    dsimp only [C]
    rw [card_sdiff_of_subset (insert_subset ub (show Q⊆B from inter_subset_right)),
      card_insert_of_notMem uq,bc,show Q.card=3 from far]
  have leaf_col (i) (im : i∈L) : mask G C i=mask G B i := by
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    have ir := (mem_inter.mp im).2
    ext y
    constructor
    · intro ym
      exact mem_inter.mpr ⟨(mem_inter.mp ym).1,(mem_sdiff.mp (mem_inter.mp ym).2).1⟩
    · intro ym
      have iy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      refine mem_inter.mpr ⟨(mem_inter.mp ym).1,mem_sdiff.mpr ⟨(mem_inter.mp ym).2,?_⟩⟩
      intro out
      rcases mem_insert.mp out with yu|m
      · exact mem_compl.mp ir (mem_union_left B ((G.mem_neighborFinset _ _).mpr (yu ▸ iy).symm))
      · exact Finset.disjoint_left.mp (mask_disjoint G sat.prop B zi) m ym
  have sum : (∑ i∈L,(mask G C i).card)=13 := by simpa only [sum_congr rfl (fun i im => congrArg card (leaf_col i im))] using leafsum
  apply thirteen G L C lc cc sum
  intro i im y ym iy
  have ir := (mem_inter.mp im).2
  have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
  have woff (t) (tr : t∈R) : ¬G.Adj w t := fun e => notMem_empty t (iso ▸
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,tr⟩ : t∈mask G R w))
  have one : mask G R i={z} := by
    ext t
    constructor
    · intro m
      rcases mem_insert.mp (only i zi m) with tz|tw
      · simpa using tz
      obtain rfl := mem_singleton.mp tw
      exact (woff i ir ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm).elim
    · intro m
      obtain rfl := mem_singleton.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi.symm,zr⟩
  have split := account i
  rw [one,card_singleton,full i (fun e => pr (e ▸ ir)) (fun e => nw (e ▸ im))] at split
  rw [leaf_col i im]
  have yb := (mem_sdiff.mp ym).1
  have yz : ¬G.Adj y z := fun e => (mem_sdiff.mp ym).2 (mem_insert_of_mem
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,yb⟩))
  have cnt := bparts y yb
  have rest := drop_center (N:=G.neighborFinset y) cover (fun m => yz ((G.mem_neighborFinset _ _).mp m))
  simp only [G.mem_neighborFinset] at rest
  change mask G R y=(if G.Adj y w then insert w (mask G L y) else mask G L y) at rest
  rw [rest] at cnt
  have dis := mask_disjoint G sat.prop A iy
  let S := mask G A i∪mask G A y
  have size : S.card=(mask G A i).card+(mask G A y).card := card_union_of_disjoint dis
  have sub : S⊆A := union_subset inter_subset_right inter_subset_right
  have upper := card_le_card sub
  by_cases yw : G.Adj y w
  · have pp : p∉S := by
      intro pm
      rcases mem_union.mp pm with m|m
      · exact neighbor_independent G sat.prop z i p (mem_inter.mp im).1 (mem_inter.mp pz).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
      · exact neighbor_independent G sat.prop w y p ((G.mem_neighborFinset _ _).mpr yw.symm) (mem_inter.mp pw).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => pp (e ▸ pa)⟩)
    rw [if_pos yw,card_insert_of_notMem (show w∉mask G L y from fun m => nw (mem_inter.mp m).2)] at cnt
    omega
  · rw [if_neg yw] at cnt
    omega

/-- If the centre of a four-leaf star and the residual isolate have a
common neighbour on each root side, the whole graph has a cut losing at
most seventeen edges. -/
theorem bilateral_star_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R,(G.neighborFinset z∩R).card=4 → ∀ w∈R,G.neighborFinset w∩R=∅ →
    ((G.neighborFinset z∩A)∩(G.neighborFinset w∩A)).Nonempty →
    ((G.neighborFinset z∩B)∩(G.neighborFinset w∩B)).Nonempty →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four z zr deg4 w wr iso near far
  by_contra bad
  obtain ⟨_,_,profiles⟩ := FourStar.star_obstruction G sat order mass cap uv six four z zr deg4 w wr iso bad
  obtain ⟨debt,_,_,shape⟩ := profiles near far
  rcases shape with a|b
  · exact oriented G sat order mass cap uv six four z zr deg4 w wr iso near a.2.1 a.2.2.2 debt
  · have run := oriented G sat order mass cap uv.symm
    dsimp only at run
    rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at run
    exact run six four z zr deg4 w wr iso far b.1 b.2.2.1 debt

#print axioms bilateral_star_cut
end Erdos23AdjacentNine.StarShared
