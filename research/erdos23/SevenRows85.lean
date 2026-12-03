import SixSingletons85

/-! The triple class and the seven singleton neighbourhoods in the degree-five frontier. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenRows85
open private N S symN fiberSum from Deficit85
open private mask mask_add Independent volume_union volume_peel internal_sum independent_zero neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private one_class_degree from OneTriple85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The exterior splits into the full row class of q and six two-element classes. -/
def TwinsAndPairs (B : Finset V) (q : V) : Prop :=
  let T := Bᶜ.filter fun v => G.neighborFinset v=G.neighborFinset q
  let P := Bᶜ\T
  q∈T ∧ T.card=3 ∧ P.card=12 ∧ (P.image (fun v => G.neighborFinset v)).card=6 ∧
    ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2

/-- Among the fifteen vertices whose neighbourhood is repeated, there is
exactly one class of three; the remaining twelve form six pairs. -/
theorem seven_row_classes (order : Fintype.card V=22)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (seven : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card=7) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    (univ.image (fun i => G.neighborFinset i)).card=14 ∧
      ∃ q,TwinsAndPairs G B q := by
  classical
  intro B
  change B.card=7 at seven
  let R := Bᶜ
  let J := R.image (N G)
  let F := fun Y : Finset V => R.filter fun v => N G v=Y
  have rc : R.card=15 := by rw [show R=Bᶜ from rfl,card_compl,order,seven]
  have lower (Y) (ym : Y∈J) : 2≤(F Y).card := by
    obtain ⟨x,xr,rfl⟩ := mem_image.mp ym
    obtain ⟨y,eq,ne⟩ : ∃ y,N G y=N G x ∧ y≠x := by
      by_contra! neg; exact mem_compl.mp xr (mem_filter.mpr ⟨mem_univ _,neg⟩)
    have yr : y∈R := mem_compl.mpr (fun ys => ne ((mem_filter.mp ys).2 x eq.symm).symm)
    have sub : ({y,x}:Finset V)⊆F (N G x) := insert_subset (mem_filter.mpr ⟨yr,eq⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨xr,rfl⟩))
    exact card_pair ne ▸ card_le_card sub
  have sum := fiberSum G R
  change (∑ Y∈J,(F Y).card)=R.card at sum
  have cover := card_union_le (B.image (N G)) J
  rw [show B.image (N G)∪J=univ.image (N G) by rw [←image_union,show B∪R=univ from union_compl _]] at cover
  have sb := card_image_le (s:=B) (f:=N G)
  have bound := sum_le_sum lower
  rw [sum_const,Nat.nsmul_eq_mul,sum] at bound
  change 14≤(univ.image (N G)).card at types
  have jc : J.card=7 := by omega
  refine ⟨show (univ.image (N G)).card=14 by omega,?_⟩
  obtain ⟨Y,ym,three⟩ : ∃ Y∈J,3≤(F Y).card := by
    by_contra! all
    have h := sum_le_sum (s:=J) (fun y m => Nat.le_of_lt_succ (all y m))
    rw [sum_const,Nat.nsmul_eq_mul,jc,sum,rc] at h; omega
  have tail := sum_erase_add J (fun y => (F y).card) ym
  rw [sum] at tail
  have pairLow (y) (m : y∈J.erase Y) := lower y (mem_of_mem_erase m)
  have minSum := sum_le_sum pairLow
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ym,jc] at minSum
  have eq3 : (F Y).card=3 := by omega
  have eqSum : (∑ _∈J.erase Y,2)=∑ y∈J.erase Y,(F y).card := by
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ym,jc]; omega
  have pair := (sum_eq_sum_iff_of_le pairLow).mp eqSum
  obtain ⟨q,qr,eq⟩ := mem_image.mp ym
  subst Y
  let T := F (N G q)
  let P := R\T
  have qm : q∈T := mem_filter.mpr ⟨qr,rfl⟩
  have tr : T⊆R := filter_subset _ _
  have pc : P.card=12 := by rw [show P=R\T from rfl,card_sdiff_of_subset tr,rc,show T.card=3 from eq3]
  have pairs (Z) (zm : Z∈P.image (N G)) : (P.filter fun v => N G v=Z).card=2 := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp zm
    have ⟨vr,vt⟩ := mem_sdiff.mp vm
    have ne : N G v≠N G q := fun e => vt (mem_filter.mpr ⟨vr,e⟩)
    have whole : (P.filter fun t => N G t=N G v)=F (N G v) := by
      ext t; simp only [P,F,T,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun z => ne (h.2.symm.trans z.2)⟩,h.2⟩⟩
    exact (congrArg Finset.card whole).trans (pair _ (mem_erase.mpr ⟨ne,mem_image_of_mem _ vr⟩)).symm
  have count := fiberSum G P
  rw [sum_congr rfl pairs,sum_const,Nat.nsmul_eq_mul,pc] at count
  exact ⟨q,qm,eq3,pc,show (P.image (N G)).card=6 by omega,pairs⟩

#print axioms seven_row_classes

/-- Counting edges and degrees after choosing a representative of each pair.
The root q belongs to the triple class. -/
theorem seven_core_counts (mass : G.edgeFinset.card=85)
    (B : Finset V) (q : V) (split : TwinsAndPairs G B q)
    (full : ∀ v∈Bᶜ,G.degree v=8) :
    let T := Bᶜ.filter fun v => G.neighborFinset v=G.neighborFinset q
    let P := Bᶜ\T
    ∃ D⊆P,D.card=6 ∧
      (∀ v,G.degree v=(G.neighborFinset v∩B).card+2*(G.neighborFinset v∩D).card+
        (if G.Adj v q then 3 else 0)) ∧
      (G.induce (B : Set V)).edgeFinset.card+35=
        4*(G.induce (D : Set V)).edgeFinset.card+6*(G.neighborFinset q∩D).card := by
  classical
  intro T P
  obtain ⟨qm,tc,pc,_,pairs⟩ := split
  have tr : T⊆Bᶜ := filter_subset _ _
  have same (v) (vm : v∈T) : N G v=N G q := (mem_filter.mp vm).2
  have dis : Disjoint P T := sdiff_disjoint
  have cover : P∪T=Bᶜ := sdiff_union_of_subset tr
  obtain ⟨D,sub,pm,twice⟩ := OneTriple85.pair_representatives G P pairs
  change ∀ x,(mask G P x).card=2*(mask G D x).card at twice
  change T.card=3 at tc
  change P.card=12 at pc
  have triple := one_class_degree G T q same
  have account (v) : G.degree v=(mask G B v).card+2*(mask G D v).card+(if G.Adj v q then 3 else 0) := by
    have eq := mask_add G v B Bᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ v).card=G.degree v by simp [mask],←cover,mask_add G v P T dis,
      twice,triple,tc] at eq; omega
  have indT : Independent G T := by
    intro v vm w wm vw
    have m : w∈N G v := (G.mem_neighborFinset _ _).mpr vw
    rw [(same v vm).trans (same w wm).symm] at m
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp m)
  have pv := FiveHighParts.induced_volume G P
  change (∑ v∈P,(mask G P v).card)=2*(G.induce (P : Set V)).edgeFinset.card at pv
  have row (w) (wm : w∈T) : (mask G P w).card=(mask G P q).card :=
    congrArg (fun A : Finset V => (A∩P).card) (same w wm)
  have rv := volume_union G P T dis
  rw [cover,independent_zero G T indT,pv,pm,sum_congr rfl row,sum_const,Nat.nsmul_eq_mul,tc,twice] at rv
  have peel := volume_peel G B Bᶜ disjoint_compl_right
  have rc : Bᶜ.card=15 := by rw [←cover,card_union_of_disjoint dis,pc,tc]
  rw [union_compl,sum_congr (s₁:=univ) rfl (fun i _ => show (mask G univ i).card=G.degree i by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass,sum_congr (s₁:=Bᶜ) rfl (fun i m => show (mask G univ i).card=8 by simpa [mask] using full i m),
    sum_const,Nat.nsmul_eq_mul,rc,rv] at peel
  have bv := FiveHighParts.induced_volume G B
  change (∑ v∈B,(mask G B v).card)=2*(G.induce (B : Set V)).edgeFinset.card at bv
  -- The representative construction contains one vertex per class.
  -- Counting its neighbours from the original graph yields its size since all pairs are full.
  have tot := sum_congr (s₁:=(univ : Finset V)) rfl (fun v _ => twice v)
  change (∑ v,(mask G P v).card)=∑ v,2*(mask G D v).card at tot
  rw [←mul_sum,internal_sum G univ P,internal_sum G univ D,
    sum_congr (s₁:=P) rfl (fun i m => show (mask G univ i).card=8 by simpa [mask] using full i (mem_sdiff.mp m).1),
    sum_congr (s₁:=D) rfl (fun i m => show (mask G univ i).card=8 by simpa [mask] using full i (mem_sdiff.mp (sub m)).1),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,pc] at tot
  refine ⟨D,sub,by omega,account,?_⟩
  rw [bv] at peel
  change _+_=2*(G.induce (B : Set V)).edgeFinset.card+_ at peel
  change _+35=4*_+6*(mask G D q).card
  omega

#print axioms seven_core_counts

open private single_edge_on from SixSingletons85

private theorem marked_endpoints (q : V) (L U D : Finset V)
    (full : ∀ u∈U,G.degree u=8)
    (degree : ∀ v,G.degree v=(mask G L v).card+(mask G U v).card+
      2*(mask G D v).card+(if G.Adj v q then 3 else 0))
    (tri : G.CliqueFree 3) (contacts : ∀ u∈U,(mask G L u).card=2) :
    (G.induce (U : Set V)).edgeFinset.card≠1 := by
  classical
  intro one
  obtain ⟨a,am,b,bm,ab,only⟩ := single_edge_on G U one
  have adj := (only a am b bm).mpr (.inl ⟨rfl,rfl⟩)
  have singleton (u v) (um : u∈U) (vm : v∈U) (uv : G.Adj u v)
      (alone : ∀ w∈U,G.Adj u w → w=v) : u∈N G q := by
    have m : mask G U u={v} := by
      apply Subset.antisymm
      · intro w wm
        exact mem_singleton.mpr (alone w (mem_inter.mp wm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1))
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vm⟩)
    have h := degree u
    rw [m,card_singleton,contacts u um,full u um] at h
    by_contra off
    have no : ¬G.Adj u q := fun e => off ((G.mem_neighborFinset _ _).mpr e.symm)
    rw [if_neg no] at h; omega
  have aq := singleton a b am bm adj (fun w wm e => ((only a am w wm).mp e).elim And.right (fun h => False.elim (ab h.1)))
  have bq := singleton b a bm am adj.symm (fun w wm e => ((only b bm w wm).mp e).elim (fun h => False.elim (ab h.1.symm)) And.right)
  exact neighbor_independent G tri q a b aq bq adj

/-- When seven singleton rows remain, the triple has at most four singleton
neighbours and there is an edge between deficient vertices. If the five has
no deficient neighbour, the four deficient vertices span exactly one edge. -/
theorem seven_row_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (seven : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun i => G.degree i<8
    let U := B\L
    ∃ q,TwinsAndPairs G B q ∧
      ((G.neighborFinset q∩B).card=0 ∨ (G.neighborFinset q∩B).card=2 ∨ (G.neighborFinset q∩B).card=4) ∧
      1≤(G.induce (L : Set V)).edgeFinset.card ∧
      ((∀ v∈L,¬G.Adj p v) →
        (G.induce (L : Set V)).edgeFinset.card=1 ∧
        (∀ u∈U,(G.neighborFinset u∩L).card=2) ∧
        ((G.induce (U : Set V)).edgeFinset.card=0 ∨ (G.induce (U : Set V)).edgeFinset.card=2)) := by
  classical
  intro B L U
  change B.card=7 at seven
  obtain ⟨_,q,classes⟩ := seven_row_classes G order types seven
  let T := Bᶜ.filter fun v => N G v=N G q
  let P := Bᶜ\T
  have qm : q∈T := classes.1
  have qout := mem_compl.mp (mem_filter.mp qm).1
  let d := fun (H : Finset V) (v : V) => (mask G H v).card
  let e := fun (H : Finset V) => (G.induce (H : Set V)).edgeFinset.card
  obtain ⟨only,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  have deg (v) (vm : v∈L) : G.degree v=5 ∨ G.degree v=7 := by
    have dv : G.degree v<8 := (mem_filter.mp vm).2
    have no6 : G.degree v≠6 := fun h => notMem_empty v (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ v,h⟩ : v∈univ.filter fun i => G.degree i=6))
    have f := floor v; omega
  have high (v) (vm : v∉L) : G.degree v=8 := by
    have h := cap v
    by_contra no
    exact vm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have lows : L=insert p (univ.filter fun i => G.degree i=7) := by
    ext v
    constructor
    · intro vm
      exact (deg v vm).elim (fun h => mem_insert.mpr (.inl (only v h))) (fun h => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    · intro m
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp m with rfl|m
      · omega
      have dv := (mem_filter.mp m).2; omega
  have lc : L.card=4 := by
    rw [lows,card_insert_of_notMem (fun m => by have h := (mem_filter.mp m).2; omega),three]
  have sub : L⊆B := fun v vm => mem_filter.mpr ⟨mem_univ _,FourContact85.all_low_rows_unique_at_five_85 G sat order mass cap types p dp bad v (mem_filter.mp vm).2⟩

  have full (v) (vm : v∈U) := high v (mem_sdiff.mp vm).2
  have uc : U.card=3 := by rw [show U=B\L from rfl,card_sdiff_of_subset sub,seven,lc]
  have dq := high q (fun m => qout (sub m))
  obtain ⟨D,_,_,degree,massEq⟩ := seven_core_counts G mass B q classes (fun v vm => high v (fun m => mem_compl.mp vm (sub m)))
  change ∀ v,G.degree v=d B v+2*d D v+(if G.Adj v q then 3 else 0) at degree
  change e B+35=4*e D+6*d D q at massEq
  have hr := degree q
  rw [dq,if_neg (G.loopless.irrefl q)] at hr
  have odd : e B%2=1 := by omega
  have dis : Disjoint L U := sdiff_disjoint.symm
  have cover : L∪U=B := by rw [union_comm]; exact sdiff_union_of_subset sub
  have byParts (v) : d B v=d L v+d U v := cover ▸ mask_add G v L U dis
  have dec (v) := degree v
  simp only [byParts] at dec
  have volume (H) : (∑ v∈H,d H v)=2*e H := FiveHighParts.induced_volume G H
  have inside := volume_union G L U dis
  change (∑ v∈L∪U,d (L∪U) v)=(∑ v∈L,d L v)+(∑ v∈U,d U v)+2*(∑ u∈U,d L u) at inside
  rw [cover,volume,volume,volume] at inside
  have tiny (H : Finset V) (hc : H.card=3) : e H≤2 := by
    have tr : (G.induce (H : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
    have bound := tr.card_edgeFinset_le
    rw [show Fintype.card (H : Set V)=H.card from Fintype.card_coe _,hc] at bound
    exact bound
  have small := tiny U uc
  have pm : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have whenIsolated (iso : ∀ v∈L,¬G.Adj p v) :
      e L%2=1 ∧ (∀ u∈U,d L u=2) ∧ (e U=0 ∨ e U=2) := by
    have two (u) (um : u∈U) : d L u=2 := by
      have cnt := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap types p dp u (full u um) (mem_filter.mp (mem_sdiff.mp um).1).2 bad
      have eq : ((N G u).filter fun i => G.degree i<8)=mask G L u := by ext i; simp [mask,L]
      change 1≤_ ∧ _≤2 ∧ _ at cnt
      rw [eq] at cnt
      have lb : 1≤d L u := cnt.1
      have ub : d L u≤2 := cnt.2.1
      by_contra off
      obtain ⟨v,pv,dv⟩ := cnt.2.2 (show d L u=1 by omega)
      exact iso v (mem_filter.mpr ⟨mem_univ _,by omega⟩) pv
    have ne : e U≠1 := marked_endpoints G q L U D full dec sat.prop two
    have sum := sum_congr (s₁:=U) rfl two
    rw [sum_const,Nat.nsmul_eq_mul,uc] at sum
    have opts : e U=0 ∨ e U=2 := by omega
    have exactEdges : e B = e L+e U+6 := by rw [sum] at inside; omega
    rw [exactEdges] at odd
    exact ⟨by rcases opts with h|h <;> rw [h] at odd <;> omega,two,opts⟩
  have positive : 1≤e L := by
    by_contra! zero
    have no : ∀ v∈L,¬G.Adj p v := by
      intro v vm adj
      have pos : 0<d L p := card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,vm⟩⟩
      have le := single_le_sum (f:=d L) (fun _ _ => Nat.zero_le _) pm
      rw [volume] at le; omega
    have h := (whenIsolated no).1; omega
  have bound : d B q≤7 := (card_le_card (show mask G B q⊆B from inter_subset_right)).trans_eq seven
  have noSix : d B q≠6 := by
    intro six
    let H := mask G B q
    have hb : H⊆B := inter_subset_right
    obtain ⟨y,one⟩ := card_eq_one.mp (show (B\H).card=1 by rw [card_sdiff_of_subset hb,seven,show H.card=6 from six])
    have clean (v) (vl : v∈L) (vh : v∈H) : d B v=0 := by
      have left : mask G B v⊆{y} := by
        intro w wm
        have off : w∉H := fun wh => neighbor_independent G sat.prop q v w (mem_inter.mp vh).1 (mem_inter.mp wh).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1)
        exact one ▸ (show w∈B\H from mem_sdiff.mpr ⟨(mem_inter.mp wm).2,off⟩)
      have ub : d B v≤1 := (card_le_card left).trans_eq (card_singleton y)
      have eq := degree v
      rw [if_pos ((G.mem_neighborFinset _ _).mp (mem_inter.mp vh).1).symm] at eq
      rcases deg v vl with h|h <;> omega
    have empty (v) (vm : v∈L) : d L v=0 := by
      by_contra nonzero
      obtain ⟨w,wm⟩ := card_pos.mp (show 0<(mask G L v).card from Nat.pos_of_ne_zero nonzero)
      obtain ⟨vw,wl⟩ := mem_inter.mp wm
      have vw' := (G.mem_neighborFinset _ _).mp vw
      have blocked (a b) (al : a∈L) (bl : b∈L) (edge : G.Adj a b) : a∉H := by
        intro m
        have pos : 0<d B a := card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,sub bl⟩⟩
        rw [clean a al m] at pos; omega
      have vy := mem_singleton.mp (one ▸ (show v∈B\H from mem_sdiff.mpr ⟨sub vm,blocked v w vm wl vw'⟩))
      have wy := mem_singleton.mp (one ▸ (show w∈B\H from mem_sdiff.mpr ⟨sub wl,blocked w v wl vm vw'.symm⟩))
      exact vw'.ne (vy.trans wy.symm)
    have h := sum_eq_zero empty
    rw [volume] at h; omega
  refine ⟨q,classes,show d B q=0 ∨ d B q=2 ∨ d B q=4 by omega,positive,?_⟩
  intro iso
  obtain ⟨eo,two,opts⟩ := whenIsolated iso
  have bound := tiny (L.erase p) (by rw [card_erase_of_mem pm,lc])
  have H : Disjoint (L.erase p) {p} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have part := volume_union G (L.erase p) {p} H
  have join : L.erase p∪{p}=L := by rw [union_singleton,insert_erase pm]
  have sing : Independent G {p} := fun i im j jm => by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _
  have no : mask G (L.erase p) p=∅ := eq_empty_iff_forall_notMem.mpr fun i im =>
    iso i (mem_of_mem_erase (mem_inter.mp im).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
  rw [join,independent_zero G _ sing,sum_singleton,no,card_empty] at part
  change (∑ v∈L,d L v)=(∑ v∈L.erase p,d (L.erase p) v)+0+2*0 at part
  rw [volume,volume] at part
  exact ⟨show e L=1 by omega,two,opts⟩

#print axioms seven_row_frontier_85

open private common_of_nonedge from ThreeSevens85

/-- If each target requires a common neighbour in the paired part, and such
a neighbour can meet at most one target, each target uses two neighbours of i. -/
theorem pair_witness_bound (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (i : V) (P W : Finset V)
    (pairs : ∀ z∈P, (P.filter fun v => G.neighborFinset v=G.neighborFinset z).card=2)
    (need : ∀ j∈W, i≠j ∧ ¬G.Adj i j ∧ ∀ z,G.Adj i z → G.Adj j z → z∈P)
    (apart : ∀ z∈P,G.Adj i z → (G.neighborFinset z∩W).card≤1) :
    2*W.card≤(G.neighborFinset i∩P).card := by
  classical
  let A := G.neighborFinset i∩P
  have lower (j) (jm : j∈W) : 2≤(mask G A j).card := by
    obtain ⟨ne,off,must⟩ := need j jm
    obtain ⟨z,iz,jz⟩ := common_of_nonedge G sat ne off
    have zp := must z iz jz
    rw [←pairs z zp]
    apply card_le_card
    intro v vm
    obtain ⟨vp,eq⟩ := mem_filter.mp vm
    have keep (x : V) (h : G.Adj x z) : v∈G.neighborFinset x := by
      apply symN G
      change x∈G.neighborFinset v
      rw [eq]
      exact (G.mem_neighborFinset _ _).mpr h.symm
    exact mem_inter.mpr ⟨keep _ jz,mem_inter.mpr ⟨keep _ iz,vp⟩⟩
  have upper (z) (zm : z∈A) : (mask G W z).card≤1 :=
    apart z (mem_inter.mp zm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)
  have h := (sum_le_sum lower).trans ((internal_sum G W A).le.trans (sum_le_sum upper))
  simpa [A,Nat.mul_comm] using h

#print axioms pair_witness_bound

end Erdos23AdjacentNine.SevenRows85
