import IsolatedHole

/-! A 4-by-4 residual with three missing pairs at one vertex cannot occur. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_add neighbor_independent Independent residual_edge_frame from AdjacentNine
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13
open private IsolatedHole.blocked IsolatedHole.Row from IsolatedHole

namespace StarHole
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def deficit (x : V) := 8-G.degree x

-- All neighbors of p in the opposite root side must avoid each row
-- containing p. Sum their individual bounds before using the deficit budget.
private theorem count_price (ht : G.CliqueFree 3) (L R F B : Finset V) (p : V)
    (rows : IsolatedHole.Row G R L F) (width : ∀ z,(mask G F z).card≤4)
    (off : mask G R p ⊆ B) (remaining : (∑ z∈B,deficit G z)+deficit G p≤2) :
    (mask G R p).card*(mask G L p).card+deficit G p≤(mask G R p).card*3+2 := by
  have price (z) (zm : z∈mask G R p) : (mask G L p).card≤3+deficit G z := by
    obtain ⟨pz,zr⟩ := mem_inter.mp zm
    have avoid := card_le_card (IsolatedHole.blocked G ht L ((G.mem_neighborFinset _ _).mp pz).symm)
    have row := rows z zr
    have bound := width z
    dsimp [deficit]
    omega
  have sum := sum_le_sum price
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
  have cover := sum_le_sum_of_subset (f:=deficit G) off
  omega

private theorem center_counts (a b d : ℕ) (ha : 1≤a) (hb : 1≤b) (limit : d≤2)
    (total : a+b+d=7) (ab : a*b+d≤a*3+2) (ba : b*a+d≤b*3+2) :
    (d=1 ∧ a=3 ∧ b=3) ∨ (d=2 ∧ ((a=2 ∧ b=3) ∨ (a=3 ∧ b=2))) := by
  rw [Nat.mul_comm b a] at ba
  have top : a≤6 := by omega
  interval_cases a <;> omega

private theorem charge_three (B : Finset V) {x y z : V} (xm : x∈B) (ym : y∈B) (zm : z∈B)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    deficit G x+deficit G y+deficit G z≤∑ t∈B,deficit G t := by
  have bound := sum_le_sum_of_subset (f:=deficit G) (s:=insert x ({y,z}:Finset V))
    (insert_subset xm (insert_subset ym (singleton_subset_iff.mpr zm)))
  rw [sum_insert (by simp [xy,xz]),sum_pair yz] at bound
  omega

-- If the opposite side has no common witness of any missing center-leaf
-- pair, the opposite neighbors of p and q are disjoint. The row of a
-- witness z and the row of an opposite neighbor y of q then both give
-- lower bounds on the deficits of the three distinct vertices z,q,y.
private theorem opposite_witness (ht : G.CliqueFree 3) (L R F T : Finset V) (p : V)
    (left : IsolatedHole.Row G L R F) (right : IsolatedHole.Row G R L F)
    (width : ∀ z,(mask G F z).card≤4)
    (vol : ∀ q∈T,(mask G L q).card+(mask G R q).card+deficit G q=5)
    (hit : ∀ q∈T,(mask G R q).Nonempty)
    (budget : ∀ z∈L,∀ q∈T,∀ y∈R,deficit G z+deficit G q+deficit G y+deficit G p≤2)
    (large : 4≤(mask G R p).card+deficit G p)
    (z : V) (zl : z∈L) (zp : G.Adj z p) (q : V) (qt : q∈T) (zq : G.Adj z q) :
    ∃ y∈R,G.Adj y p ∧ ∃ t∈T,G.Adj y t := by
  by_contra! none
  have dis : Disjoint (mask G R p) (mask G R q) := Finset.disjoint_left.mpr (by
    intro y yp yq
    exact none y (mem_inter.mp yp).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp yp).1).symm q qt
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp yq).1).symm)
  have avoid := card_le_card (union_subset (IsolatedHole.blocked G ht R zp) (IsolatedHole.blocked G ht R zq))
  rw [card_union_of_disjoint dis] at avoid
  obtain ⟨y,yq⟩ := hit q qt
  have yr := (mem_inter.mp yq).2
  have back := card_le_card (IsolatedHole.blocked G ht L ((G.mem_neighborFinset _ _).mp (mem_inter.mp yq).1).symm)
  have row := left z zl
  have col := right y yr
  have wz := width z
  have wy := width y
  have total := vol q qt
  have cost := budget z zl q qt y yr
  dsimp [deficit] at total cost large
  omega

-- When a side has three neighbors of p, a full opposite mixed witness
-- uses up all three missing opposite rows. It sees every leaf. A neighbor
-- of s on that side can consequently see only s, which costs a deficit.
private theorem saturated_price (ht : G.CliqueFree 3) (L R F T : Finset V) (p s : V)
    (left : IsolatedHole.Row G L R F) (right : IsolatedHole.Row G R L F)
    (width : ∀ z,(mask G F z).card≤4) (ps : G.Adj p s)
    (widthT : (insert p T).card=4)
    (mixed : ∀ z,G.Adj z p → (∃ q∈T,G.Adj z q) → mask G F z⊆insert p T)
    (onlyS : ∀ y,G.Adj y s → (∀ q∈T,¬G.Adj y q) → mask G F y={s})
    (hit : (mask G L s).Nonempty)
    (three : (mask G R p).card=3)
    (z : V) (zl : z∈L) (zp : G.Adj z p) (zt : ∃ q∈T,G.Adj z q)
    (y : V) (yr : y∈R) (ys : G.Adj y s) :
    1≤deficit G z+deficit G y := by
  by_contra! small
  have dz : 8-G.degree z=0 := by unfold deficit at small; omega
  have dy : 8-G.degree y=0 := by unfold deficit at small; omega
  have row := left z zl
  rw [dz,add_zero] at row
  have sub := IsolatedHole.blocked G ht R zp
  have bound := card_le_card sub
  have upper := width z
  have exactS := eq_of_subset_of_card_le (mixed z zp zt) (by omega)
  have exactR := eq_of_subset_of_card_le sub (by omega)
  have noLeaf (q) (qm : q∈T) : ¬G.Adj y q := by
    intro yq
    have inS : q∈mask G F z := exactS.symm ▸ mem_insert_of_mem qm
    have zq := (G.mem_neighborFinset _ _).mp (mem_inter.mp inS).1
    have ym := IsolatedHole.blocked G ht R zq (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yq.symm,yr⟩)
    rw [←exactR] at ym
    exact neighbor_independent G ht y p s (by exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm)
      ((G.mem_neighborFinset _ _).mpr ys) ps
  have col := right y yr
  rw [onlyS y ys noLeaf,card_singleton,dy] at col
  have need := card_le_card (IsolatedHole.blocked G ht L ys)
  have pos := card_pos.mpr hit
  omega

/-- Three missing pairs at one vertex of a 4-by-4 residual are
incompatible with the degree and maximality assumptions themselves. -/
theorem adjacent_sevens_thirteen_no_four_star_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → P.card=4 → Q.card=4 →
      (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈Q,∀ j∈Q,¬G.Adj i j) →
      ¬∃ p∈P,∃ s∈Q,(∀ j∈Q,G.Adj p j ↔ j=s) ∧ (∀ i∈P,i≠p → ∀ j∈Q,G.Adj i j) := by
  classical
  rintro F size P Q cover dis pc qc ip iq ⟨p,pm,s,sm,unique,free⟩
  let T := Q.erase s
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let B : Finset V := ({u,v}:Finset V)ᶜ
  let B₀ := B.erase p
  have ps := (unique s sm).mpr rfl
  have pf : p∈F := cover ▸ mem_union_left Q pm
  have sf : s∈F := cover ▸ mem_union_right P sm
  have tf {q} (qt : q∈T) : q∈F := cover ▸ mem_union_right P (mem_erase.mp qt).2
  have sep {i j} (iP : i∈P) (jQ : j∈Q) : i≠j := fun eq => Finset.disjoint_left.mp dis iP (eq ▸ jQ)
  have tc : T.card=3 := by change (Q.erase s).card=3; rw [card_erase_of_mem sm,qc]
  have pt : p∉T := fun m => Finset.disjoint_left.mp dis pm (mem_erase.mp m).2
  have four : (insert p T).card=4 := by rw [card_insert_of_notMem pt,tc]
  have triangle {z i j : V} (zi : G.Adj z i) (zj : G.Adj z j) : ¬G.Adj i j :=
    neighbor_independent G sat.prop z _ _ ((G.mem_neighborFinset _ _).mpr zi) ((G.mem_neighborFinset _ _).mpr zj)
  have mixed (z) (zp : G.Adj z p) (zt : ∃ q∈T,G.Adj z q) : mask G F z⊆insert p T := by
    obtain ⟨q,qt,zq⟩ := zt
    intro i im
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
    · exact mem_insert.mpr (Or.inl (by by_contra ne; exact triangle zi zq (free i iP ne q (mem_erase.mp qt).2)))
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => triangle zp zi (eq ▸ ps),iQ⟩)
  have onlyS (z) (zs : G.Adj z s) (none : ∀ q∈T,¬G.Adj z q) : mask G F z={s} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zs,sf⟩))
    intro i im
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
    · have edge : G.Adj i s := by by_cases eq : i=p; exact eq ▸ ps; exact free i iP eq s sm
      exact False.elim (triangle zi zs edge)
    · exact mem_singleton.mpr (by by_contra neq; exact none i (mem_erase.mpr ⟨neq,iQ⟩) zi)
  have width (z) : (mask G F z).card≤4 := by
    by_cases onQ : ∃ j∈Q,G.Adj z j
    · obtain ⟨j,jQ,zj⟩ := onQ
      by_cases zp : G.Adj z p
      · have jt : j∈T := mem_erase.mpr ⟨fun eq => triangle zp zj (eq ▸ ps),jQ⟩
        exact (card_le_card (mixed z zp ⟨j,jt,zj⟩)).trans_eq four
      · rw [←qc]
        apply card_le_card
        intro i im
        have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
        rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
        · exact False.elim (triangle zi zj (free i iP (fun eq => zp (eq ▸ zi)) _ jQ))
        · exact iQ
    · rw [←pc]
      apply card_le_card
      intro i im
      exact (mem_union.mp (cover.symm ▸ (mem_inter.mp im).2)).resolve_right
        (fun iQ => onQ ⟨i,iQ,(G.mem_neighborFinset _ _).mp (mem_inter.mp im).1⟩)
  have fp : mask G F p={s} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ps,sf⟩))
    intro i im
    have pi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
    · exact False.elim (ip p pm i iP pi)
    · exact mem_singleton.mpr ((unique i iQ).mp pi)
  have fq (q) (qt : q∈T) : mask G F q=P.erase p := by
    ext i
    constructor
    · intro im
      have qi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      rcases mem_union.mp (cover.symm ▸ (mem_inter.mp im).2) with iP|iQ
      · exact mem_erase.mpr ⟨fun eq => (mem_erase.mp qt).1 ((unique q (mem_erase.mp qt).2).mp (eq ▸ qi.symm)),iP⟩
      · exact False.elim (iq q (mem_erase.mp qt).2 i iQ qi)
    · intro m
      obtain ⟨ne,iP⟩ := mem_erase.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (free i iP ne q (mem_erase.mp qt).2).symm,cover ▸ mem_union_left Q iP⟩
  obtain ⟨split,apart,_,_,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  change Disjoint U D at apart
  have volume (x) (xf : x∈F) :
      (mask G U x).card+(mask G D x).card+deficit G x+(mask G F x).card=8 := by
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 x xf
    change (mask G C x).card+((mask G F x).card+deficit G x)=8 at h
    rw [←split,mask_add G x U D apart] at h
    omega
  have volQ (q) (qt : q∈T) : (mask G U q).card+(mask G D q).card+deficit G q=5 := by
    have h := volume q (tf qt)
    rw [fq q qt,card_erase_of_mem pm,pc] at h
    omega
  have volQ' (q) (qt : q∈T) : (mask G D q).card+(mask G U q).card+deficit G q=5 := by rw [Nat.add_comm (mask G D q).card]; exact volQ q qt
  have touch (k l x : V) (kl : G.Adj k l) (kx : ¬G.Adj k x) (lx : ¬G.Adj l x) :
      (mask G ((G.neighborFinset k).erase l) x).Nonempty := by
    obtain ⟨z,kz,xz⟩ := ResidualSupports.common_neighbor G sat (show k≠x from fun eq => lx (eq ▸ kl.symm)) kx
    exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,mem_erase.mpr ⟨fun eq => lx (eq ▸ xz.symm),(G.mem_neighborFinset _ _).mpr kz⟩⟩⟩
  have hits (x) (xf : x∈F) : (mask G U x).Nonempty ∧ (mask G D x).Nonempty := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    exact ⟨touch u v x uv n.1 n.2,touch v u x uv.symm n.2 n.1⟩
  have fb (x) (xf : x∈F) : x∈B := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact n.2 uv.symm
    · exact n.1 uv
  have info (x) (xm : x∈C) : x∈B₀ ∧ x∉F := by
    have off : x∉F := fun xf => (mem_compl.mp xf) (mem_sdiff.mp xm).1
    exact ⟨mem_erase.mpr ⟨fun eq => off (eq ▸ pf),mem_compl.mpr (mem_sdiff.mp xm).2⟩,off⟩
  have ui (x) (xm : x∈U) := info x (split ▸ mem_union_left D xm)
  have di (x) (xm : x∈D) := info x (split ▸ mem_union_right U xm)
  have remaining : (∑ z∈B₀,deficit G z)+deficit G p≤2 := by
    rw [show B₀=B.erase p from rfl,sum_erase_add B (deficit G) (fb p pf)]
    exact FullCycle.nonroot_budget G order mass cap uv du dv B disjoint_compl_right
  obtain ⟨_,rowU,rowD,_⟩ := adjacent_sevens_thirteen_central_pairs_86 G sat order mass cap uv du dv size
  let a := (mask G U p).card
  let b := (mask G D p).card
  have priceA := count_price G sat.prop D U F B₀ p rowU width (fun z m => (ui z (mem_inter.mp m).2).1) remaining
  have priceB := count_price G sat.prop U D F B₀ p rowD width (fun z m => (di z (mem_inter.mp m).2).1) remaining
  have total := volume p pf
  rw [fp,card_singleton] at total
  have nums := center_counts a b (deficit G p) (card_pos.mpr (hits p pf).1) (card_pos.mpr (hits p pf).2)
    (by omega) (by dsimp [a,b]; omega) priceA priceB
  have ap : 4≤a+deficit G p := by rcases nums with h|h; omega; rcases h.2 <;> omega
  have bp : 4≤b+deficit G p := by rcases nums with h|h; omega; rcases h.2 <;> omega
  have costs (x) (xu : x∈U) (q) (qt : q∈T) (y) (yd : y∈D) : deficit G x+deficit G q+deficit G y+deficit G p≤2 := by
    have m := charge_three G B₀ (ui x xu).1 (mem_erase.mpr ⟨(sep pm (mem_erase.mp qt).2).symm,fb q (tf qt)⟩)
      (di y yd).1 (fun eq => (ui x xu).2 (eq ▸ tf qt)) (fun eq => Finset.disjoint_left.mp apart xu (eq ▸ yd))
      (fun eq => (di y yd).2 (eq ▸ tf qt))
    omega
  let Mix (L : Finset V) := ∃ z∈L,G.Adj z p ∧ ∃ q∈T,G.Adj z q
  have forward : Mix U → Mix D := by
    rintro ⟨z,zm,zp,q,qt,zq⟩
    exact opposite_witness G sat.prop U D F T p rowU rowD width volQ (fun q qt => (hits q (tf qt)).2)
      costs bp z zm zp q qt zq
  have backward : Mix D → Mix U := by
    rintro ⟨z,zm,zp,q,qt,zq⟩
    exact opposite_witness G sat.prop D U F T p rowD rowU width volQ' (fun q qt => (hits q (tf qt)).1)
      (fun y yd q qt x xu => by have := costs x xu q qt y yd; omega) ap z zm zp q qt zq
  have first : Mix U ∨ Mix D := by
    obtain ⟨q,qt⟩ := card_pos.mp (show 0<T.card by omega)
    obtain ⟨z,pz,qz⟩ := ResidualSupports.common_neighbor G sat (sep pm (mem_erase.mp qt).2)
      (fun e => (mem_erase.mp qt).1 ((unique q (mem_erase.mp qt).2).mp e))
    have out : z∉F := by
      intro m
      rcases mem_union.mp (cover.symm ▸ m) with pu|qv
      · exact ip p pm z pu pz
      · exact iq q (mem_erase.mp qt).2 z qv qz
    have zn : z∈G.neighborFinset u∪G.neighborFinset v := by by_contra h; exact out (mem_compl.mpr h)
    have roots : z∉({u,v}:Finset V) := by
      have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact pn.1 pz.symm
      · exact pn.2 pz.symm
    have cen : z∈C := mem_sdiff.mpr ⟨zn,roots⟩
    rcases mem_union.mp (split.symm ▸ cen) with zm|zm
    · exact Or.inl ⟨z,zm,pz.symm,q,qt,qz.symm⟩
    · exact Or.inr ⟨z,zm,pz.symm,q,qt,qz.symm⟩
  have mx : Mix U := first.elim id backward
  obtain ⟨zD,zd,zDp,ztD⟩ := forward mx
  obtain ⟨zU,zu,zUp,ztU⟩ := mx
  obtain ⟨wU,wu'⟩ := (hits s sf).1
  obtain ⟨wD,wd'⟩ := (hits s sf).2
  obtain ⟨swU,wu⟩ := mem_inter.mp wu'
  obtain ⟨swD,wd⟩ := mem_inter.mp wd'
  have wUs := ((G.mem_neighborFinset _ _).mp swU).symm
  have wDs := ((G.mem_neighborFinset _ _).mp swD).symm
  have chargeU (hb : b=3) := saturated_price G sat.prop U D F T p s rowU rowD width ps four mixed onlyS
    (hits s sf).1 hb zU zu zUp ztU wD wd wDs
  have chargeD (ha : a=3) := saturated_price G sat.prop D U F T p s rowD rowU width ps four mixed onlyS
    (hits s sf).2 ha zD zd zDp ztD wU wu wUs
  let I : Finset V := {zU,wD}
  let J : Finset V := {zD,wU}
  have sides {i j : V} (iU : i∈U) (jD : j∈D) : i≠j := fun e => Finset.disjoint_left.mp apart iU (e ▸ jD)
  have zune : zU≠wU := fun e => triangle (e ▸ zUp) wUs ps
  have zdne : zD≠wD := fun e => triangle (e ▸ zDp) wDs ps
  have ij : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro x xm xn
    simp only [I,J,mem_insert,mem_singleton] at xm xn
    rcases xm with rfl|rfl
    · exact xn.elim (sides zu zd) zune
    · exact xn.elim zdne.symm (sides wu wd).symm
  have sub : I∪J⊆B₀ := union_subset (insert_subset (ui _ zu).1 (singleton_subset_iff.mpr (di _ wd).1))
    (insert_subset (di _ zd).1 (singleton_subset_iff.mpr (ui _ wu).1))
  have joint := sum_le_sum_of_subset (f:=deficit G) sub
  rw [sum_union ij,show I=({zU,wD}:Finset V) from rfl,show J=({zD,wU}:Finset V) from rfl,
    sum_pair (sides zu wd),sum_pair (sides wu zd).symm] at joint
  rcases nums with ⟨dp,ha,hb⟩|⟨dp,h⟩
  · have := chargeU hb; have := chargeD ha; omega
  · rcases h with ⟨_,hb⟩|⟨ha,_⟩
    · have := chargeU hb; omega
    · have := chargeD ha; omega

#print axioms adjacent_sevens_thirteen_no_four_star_86
open private volume_union independent_zero internal_sum FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.count_holes DenseThirteen.holes from Thirteen

-- If every missing pair uses r, the thirteen cross edges leave exactly
-- one neighbor of r. This converts the missing-pair description into
-- the three-edge star already excluded above.
private theorem off_center (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    {F P Q : Finset V} (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (cover : P∪Q=F) (dis : Disjoint P Q) (pc : P.card=4) (qc : Q.card=4)
    (ip : Independent G P) (iq : Independent G Q) {p : V} (pm : p∈P) :
    (∑ i∈P,(mask G Q i).card)=13 ∧ ∃ i∈P,∃ j∈Q,i≠p ∧ ¬G.Adj i j := by
  classical
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have split := volume_union G P Q dis
  rw [cover,vol,size,independent_zero G P ip,independent_zero G Q iq,internal_sum G Q P] at split
  have cross : (∑ i∈P,(mask G Q i).card)=13 := by omega
  refine ⟨cross,?_⟩
  by_contra! all
  have rest (i) (im : i∈P.erase p) : mask G Q i=Q := Subset.antisymm inter_subset_right (fun _ jm =>
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (all i (mem_erase.mp im).2 _ jm (mem_erase.mp im).1),jm⟩)
  have peel := sum_erase_add P (fun i => (mask G Q i).card) pm
  have fixed := sum_congr (s₁:=P.erase p) rfl (fun i im => congrArg card (rest i im))
  rw [sum_const,card_erase_of_mem pm,pc,qc,Nat.nsmul_eq_mul] at fixed
  change (∑ i∈P.erase p,(mask G Q i).card)+(mask G Q p).card=_ at peel
  obtain ⟨s,one⟩ := card_eq_one.mp (show (mask G Q p).card=1 by omega)
  have m : s∈mask G Q p := one.symm ▸ mem_singleton_self _
  subst F
  apply adjacent_sevens_thirteen_no_four_star_86 G sat order mass cap uv du dv size P Q cover dis pc qc ip iq
  refine ⟨p,pm,s,(mem_inter.mp m).2,?_,fun i im ne j jm => all i im j jm ne⟩
  intro j jm
  exact ⟨fun e => mem_singleton.mp (one ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩ : j∈mask G Q p)),
    fun eq => eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩

/-- If the seventeen-edge cut fails, a balanced thirteen-edge residual
must be K4,4 minus precisely three corners of a 2-by-2 rectangle:
the missing pairs form a path of length three. -/
theorem adjacent_sevens_thirteen_path_or_unbalanced_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      ((P.card=3 ∧ Q.card=5) ∨ (P.card=4 ∧ Q.card=4 ∧
        ∃ p∈P,∃ r∈P,∃ q∈Q,∃ s∈Q,p≠r ∧ q≠s ∧
          ((P ×ˢ Q).filter (fun e => ¬G.Adj e.1 e.2))={(p,q),(r,q),(p,s)})) := by
  classical
  intro F size
  obtain ⟨P,Q,cover,dis,ip,iq,shape,p,pm,q,qm,gap,clean⟩ :=
    IsolatedHole.adjacent_sevens_thirteen_missing_cross_86 G sat order mass cap uv du dv bad size
  refine ⟨P,Q,cover,dis,ip,iq,?_⟩
  rcases shape with small|⟨pc,qc⟩
  · exact Or.inl small
  obtain ⟨cross,r,rm,t,tm,rp,rt⟩ := off_center G sat order mass cap uv du dv rfl size cover dis pc qc ip iq pm
  obtain ⟨_,s,sm,h,hm,sq,sh⟩ := off_center G sat order mass cap uv du dv rfl size
    ((union_comm ..).trans cover) dis.symm qc pc iq ip qm
  have tq : t=q := by by_contra ne; exact rt (clean r rm t tm rp ne)
  have hpeq : h=p := by by_contra ne; exact sh (clean h hm s sm ne sq).symm
  subst t
  subst h
  let H := (P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2
  have tally := DenseThirteen.count_holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at tally
  rw [cross,pc,qc] at tally
  have three : H.card=3 := by omega
  have h1 : (p,q)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨pm,qm⟩,gap⟩
  have h2 : (r,q)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨rm,qm⟩,rt⟩
  have h3 : (p,s)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨pm,sm⟩,fun ps => sh ps.symm⟩
  have sub : ({(p,q),(r,q),(p,s)}:Finset (V×V))⊆H := insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))
  have n : ({(p,q),(r,q),(p,s)}:Finset (V×V)).card=3 := by simp [rp,rp.symm,sq.symm]
  exact Or.inr ⟨pc,qc,p,pm,r,rm,q,qm,s,sm,rp.symm,sq.symm,(eq_of_subset_of_card_le sub (by omega)).symm⟩

#print axioms adjacent_sevens_thirteen_path_or_unbalanced_86

end StarHole
end Erdos23AdjacentNine
