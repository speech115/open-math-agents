import SixPairTen85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixPairKeys85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private hits from ThreeSixCut85
open private partner restore from ThreeSixTraces85
open private mask neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Frame (G : SimpleGraph V) : Prop where
  lowSingle : lows G⊆S G
  even : ∀ x∈S G,2 ∣ (mask G (S G) x).card

variable (K : Case G) (F : Frame G)

include K in
private theorem row_size {x} (xm : x∈singleHits G) : (highPart G x).card=7 := by
  have h := card_sdiff_add_card_inter (N G x) (lows G)
  rw [G.card_neighborFinset_eq_degree,high K (mem_sdiff.mp (mem_filter.mp xm).1).2] at h
  have one := (mem_filter.mp xm).2
  change (N G x∩lows G).card=1 at one
  change (highPart G x).card+_=8 at h; omega

include K F

private theorem neighbour_of_frame {x} (xm : x∈singleHits G) :
    ∃ w∈highPart G x,w∈roots G := by
  classical
  obtain ⟨a,_,al,_,_,one,_⟩ := partner K xm
  let Y := highPart G x
  have row : N G x=insert a Y := restore x one
  have ax : a∈N G x := row ▸ mem_insert_self ..
  have xs := (mem_sdiff.mp (mem_filter.mp xm).1).1
  have two : 2≤(mask G (S G) x).card := by
    have pos : 0<(mask G (S G) x).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨ax,F.lowSingle al⟩⟩
    have parity := F.even x xs
    omega
  obtain ⟨w,wm,wa⟩ : ∃ w∈mask G (S G) x,w≠a := by
    by_contra! h
    have le := card_le_card (show mask G (S G) x⊆{a} from fun i m => mem_singleton.mpr (h i m))
    rw [card_singleton] at le; omega
  obtain ⟨wx,ws⟩ := mem_inter.mp wm
  have wy : w∈Y := (mem_insert.mp (row ▸ wx)).resolve_left wa
  have wr : w∈roots G := mem_sdiff.mpr ⟨ws,(mem_sdiff.mp wy).2⟩
  exact ⟨w,wy,wr⟩

omit F in
private theorem data_of_hit {x} (xm : x∈singleHits G)
    (contact : ∃ w∈highPart G x,w∈roots G) :
    ∃ a z w b, a∈lows G ∧ z∈lows G ∧ b∈lows G ∧ G.Adj a z ∧
      a≠b ∧ z≠b ∧ N G x=insert a (highPart G x) ∧ w∈highPart G x ∧ G.Adj w b ∧
      mask G (lows G) w={b} ∧ w∈singleHits G ∧
      2≤(univ.filter fun t => N G t=insert z (highPart G x)).card := by
  classical
  obtain ⟨a,z,al,zl,az,one,targets⟩ := partner K xm
  let Y := highPart G x
  have row : N G x=insert a Y := restore x one
  have ax : a∈N G x := row ▸ mem_insert_self ..
  obtain ⟨w,wy,wr⟩ := contact
  have wx := (mem_sdiff.mp wy).1
  obtain ⟨b,bm⟩ := hits K wr
  obtain ⟨bw,bl⟩ := mem_inter.mp bm
  have wb := (G.mem_neighborFinset _ _).mp bw
  obtain ⟨t,tm⟩ := card_pos.mp (show 0<(univ.filter fun t => N G t=insert z Y).card by change 2≤(univ.filter fun t => N G t=insert z Y).card at targets; omega)
  have tr := (mem_filter.mp tm).2
  have wn : w∈N G t := tr ▸ mem_insert_of_mem wy
  have zn : z∈N G t := tr ▸ mem_insert_self ..
  have na : a∉N G w := fun m => neighbor_independent G K.sat.prop x w a wx ax ((G.mem_neighborFinset _ _).mp m)
  have nz : z∉N G w := fun m => neighbor_independent G K.sat.prop t w z wn zn ((G.mem_neighborFinset _ _).mp m)
  have ab : a≠b := fun eq => na (eq ▸ bw)
  have zb : z≠b := fun eq => nz (eq ▸ bw)
  have only : lows G={a,z,b} := by
    apply Eq.symm; apply eq_of_subset_of_card_le (insert_subset al (insert_subset zl (singleton_subset_iff.mpr bl)))
    rw [low_count K]; simp [az.ne,ab,zb]
  have oneW : mask G (lows G) w={b} := by
    ext i
    constructor
    · intro im
      obtain ⟨iw,il⟩ := mem_inter.mp im
      rw [only] at il
      simp only [mem_insert,mem_singleton] at il
      rcases il with rfl|rfl|rfl
      · exact (na iw).elim
      · exact (nz iw).elim
      · exact mem_singleton_self _
    · intro im; exact (mem_singleton.mp im) ▸ bm
  have wh : w∈singleHits G := mem_filter.mpr ⟨wr,by rw [oneW,card_singleton]⟩
  exact ⟨a,z,w,b,al,zl,bl,az,ab,zb,row,wy,wb,oneW,wh,targets⟩

omit F in
/-- When one hit exists, the third low must also have a low neighbour.
Thus the three low vertices span at least two edges. -/
theorem two_low_edges_of_contact {x} (xm : x∈singleHits G)
    (contact : ∃ w∈highPart G x,w∈roots G) : 2≤edgesOn G (lows G) := by
  obtain ⟨a,z,w,b,al,zl,bl,az,ab,zb,_,_,_,one,wh,_⟩ := data_of_hit K xm contact
  obtain ⟨b',u,_,ul,bu,seen,_⟩ := partner K wh
  have bb : b=b' := singleton_inj.mp (one.symm.trans seen)
  subst b'
  let H := G.induce (lows G : Set V)
  let av : (lows G : Set V) := ⟨a,al⟩
  let zv : (lows G : Set V) := ⟨z,zl⟩
  let bv : (lows G : Set V) := ⟨b,bl⟩
  let uv : (lows G : Set V) := ⟨u,ul⟩
  have h₁ : s(av,zv)∈H.edgeFinset := H.mem_edgeFinset.mpr az
  have h₂ : s(bv,uv)∈H.edgeFinset := H.mem_edgeFinset.mpr bu
  have dif : s(av,zv)≠s(bv,uv) := by
    intro eq
    have m : bv∈s(av,zv) := eq ▸ Sym2.mem_mk_left bv uv
    rcases Sym2.mem_iff.mp m with h|h
    · exact ab (congrArg Subtype.val h).symm
    · exact zb (congrArg Subtype.val h).symm
  exact (card_pair dif) ▸ card_le_card (insert_subset h₁ (singleton_subset_iff.mpr h₂))

theorem two_low_edges {x} (xm : x∈singleHits G) : 2≤edgesOn G (lows G) :=
  two_low_edges_of_contact K xm (neighbour_of_frame K F xm)

omit F in
theorem origin_unique_of_contact {x y} (xm : x∈singleHits G) (ym : y∈singleHits G)
    (eq : highPart G x=highPart G y) (contact : ∃ w∈highPart G x,w∈roots G) : x=y := by
  classical
  obtain ⟨a,z,w,b,al,zl,bl,az,ab,zb,row,wy,wb,_,_,targets⟩ := data_of_hit K xm contact
  obtain ⟨c,_,cl,_,_,one,_⟩ := partner K ym
  have yr := restore (G:=G) y one
  rw [←eq] at yr
  have only : lows G={a,z,b} := by
    apply Eq.symm; apply eq_of_subset_of_card_le (insert_subset al (insert_subset zl (singleton_subset_iff.mpr bl)))
    rw [low_count K]; simp [az.ne,ab,zb]
  rw [only] at cl
  simp only [mem_insert,mem_singleton] at cl
  rcases cl with rfl|rfl|rfl
  · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 x (row.trans yr.symm)
  · let T := univ.filter fun t => N G t=insert c (highPart G x)
    have sub : T⊆{y} := fun t tm => mem_singleton.mpr ((mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 t
      ((mem_filter.mp tm).2.trans yr.symm))
    have le := card_le_card sub; rw [card_singleton] at le
    change 2≤T.card at targets
    omega
  · exact (neighbor_independent G K.sat.prop y w c (show w∈N G y from yr ▸ mem_insert_of_mem wy)
      (show c∈N G y from yr ▸ mem_insert_self ..) wb).elim

private theorem injective_key : Set.InjOn (highPart G) (singleHits G : Set V) :=
  fun _ xm _ ym eq => origin_unique_of_contact K xm ym eq (neighbour_of_frame K F xm)

omit F in
/-- Distinct one-hit traces have disjoint sets of repeated witnesses. -/
theorem double_copies_of_inj (inj : Set.InjOn (highPart G) (singleHits G : Set V)) : 2*(singleHits G).card≤(copies G).card := by
  classical
  let B := singleHits G
  let C := copies G
  let key := highPart G
  let J := (B∪C).image key
  have bound (Y : Finset V) : 2*(B.filter fun x => key x=Y).card≤(C.filter fun v => key v=Y).card := by
    let P := B.filter fun x => key x=Y
    by_cases empty : P=∅
    · change 2*P.card≤_; simp [empty]
    obtain ⟨x,xp⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨xm,xkey⟩ := mem_filter.mp xp
    have one : P={x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr xp)
      intro y yp
      exact mem_singleton.mpr (inj (mem_filter.mp yp).1 xm ((mem_filter.mp yp).2.trans xkey.symm))
    change 2*P.card≤_
    rw [one,card_singleton,mul_one]
    obtain ⟨_,z,_,zl,_,_,many⟩ := partner K xm
    change key x=Y at xkey
    rw [show highPart G x=Y from xkey] at many
    let T := univ.filter fun t => N G t=insert z Y
    have sep : Disjoint Y (lows G) := xkey ▸ (show Disjoint (highPart G x) (lows G) from disjoint_sdiff_self_left)
    have sz : Y.card=7 := xkey ▸ row_size K xm
    have sub : T⊆C.filter (fun v => key v=Y) := by
      intro v vm
      have row := (mem_filter.mp vm).2
      change N G v=insert z Y at row
      have dv := congrArg card row
      rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => disjoint_left.mp sep h zl),sz] at dv
      have notSingle : v∉S G := by
        intro vs
        have sm : T⊆{v} := fun t tm => mem_singleton.mpr ((mem_filter.mp vs).2 t ((mem_filter.mp tm).2.trans row.symm))
        have h := card_le_card sm; rw [card_singleton] at h; change 2≤T.card at many; omega
      have cn : v∈C := mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_union.mp m).elim notSingle
        (fun l => by have := (mem_filter.mp l).2; omega)),⟨z,mem_inter.mpr ⟨(show z∈N G v from row ▸ mem_insert_self ..),zl⟩⟩⟩
      refine mem_filter.mpr ⟨cn,?_⟩
      change N G v \ lows G=Y
      rw [row]; ext i
      simp only [mem_sdiff,mem_insert]
      exact ⟨fun ⟨h,n⟩ => h.elim (fun e => (n (e ▸ zl)).elim) id,
        fun h => ⟨Or.inr h,fun m => disjoint_left.mp sep h m⟩⟩
    exact many.trans (card_le_card sub)
  have total (D : Finset V) (d : D⊆B∪C) : (∑ Y∈J,(D.filter fun x => key x=Y).card)=D.card := by
    have h := sum_fiberwise_of_maps_to (s:=D) (t:=J) (g:=key) (fun _ m => mem_image_of_mem _ (d m)) (fun _ => (1:ℕ))
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using h
  have h := sum_le_sum (s:=J) (fun Y _ => bound Y)
  rwa [←mul_sum,total B subset_union_left,total C subset_union_right] at h

theorem double_copies : 2*(singleHits G).card≤(copies G).card :=
  double_copies_of_inj K (injective_key K F)

#print axioms origin_unique_of_contact
#print axioms two_low_edges_of_contact
#print axioms double_copies_of_inj
#print axioms two_low_edges
#print axioms double_copies
end Erdos23AdjacentNine.SixPairKeys85
