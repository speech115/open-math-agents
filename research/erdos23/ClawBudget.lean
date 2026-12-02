import ResidualPath

/-! Cuts for a residual graph whose edges all meet a single vertex. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ClawBudget

open private Independent mask mask_add mask_disjoint neighbor_independent
  diagonal_loss shift_into from AdjacentNine

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Put the hub alone on the second root side. Move across the neighbours of
a chosen vertex that lie on the first side and miss the hub. The opposite
neighbours of the chosen vertex give a lower bound on the saving. -/
theorem neighborhood_switch (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ h∈R, (∀ x∈R,∀ y∈R,G.Adj x y → x=h ∨ y=h) → ∀ z : V,
    let I := R.erase h
    let J := (G.neighborFinset z∩A)\G.neighborFinset h
    let cost := (G.neighborFinset h∩B).card+∑ i∈I,(G.neighborFinset i∩A).card
    ∃ c : V → Bool, lossOn G univ c+4*(J.card*(G.neighborFinset z∩B).card)≤
      2*(cost+8*J.card+∑ x∈J,(8-G.degree x)) := by
  classical
  intro A B R h hr center z I J cost
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ar : Disjoint A R := (show Disjoint (A∪B) R from disjoint_compl_right).mono_left subset_union_left
  have br : Disjoint B R := (show Disjoint (A∪B) R from disjoint_compl_right).mono_left subset_union_right
  have ia : Independent G A := fun x xm y ym => neighbor_independent G ht u x y xm ym
  have ib : Independent G B := fun x xm y ym => neighbor_independent G ht v x y xm ym
  have ih : Independent G {h} := by
    intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl h
  have ii : Independent G I := by
    intro x xm y ym e
    exact (center x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) e).elim (ne_of_mem_erase xm) (ne_of_mem_erase ym)
  have part : (B∪{h})ᶜ=A∪I := by
    ext x
    by_cases xa : x∈A <;> by_cases xb : x∈B <;> by_cases xh : x=h <;>
      simp_all [R,I,Finset.disjoint_left]
  have initial := diagonal_loss G B A {h} I (br.mono_right (singleton_subset_iff.mpr hr))
    (ar.mono_right (erase_subset _ _)) part ib ia ih ii
  have init : lossOn G univ (fun x => decide (x∈B∪{h}))=2*cost := by
    simpa only [cost,mask,sum_singleton] using initial
  have ja : J⊆A := fun _ xm => (mem_inter.mp (mem_sdiff.mp xm).1).2
  have hj : h∉J := fun m => (disjoint_left.mp ar) (ja m) hr
  have dis : Disjoint (B∪{h}) J := disjoint_union_left.mpr
    ⟨ab.symm.mono_right ja,disjoint_singleton_left.mpr hj⟩
  have move := shift_into G (B∪{h}) J dis (fun x xm y ym => ia x (ja xm) y (ja ym))
  rw [init] at move
  have row (x) (xm : x∈J) : (mask G (B∪{h}) x).card+(mask G B z).card≤8 := by
    have nop : ¬ G.Adj x h := fun e => (mem_sdiff.mp xm).2 ((G.mem_neighborFinset _ _).mpr e.symm)
    have zero : mask G {h} x=∅ := by ext t; simp [mask]; aesop
    rw [mask_add G x B {h} (br.mono_right (singleton_subset_iff.mpr hr)),zero,card_empty,add_zero]
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_sdiff.mp xm).1).1
    have sep := mask_disjoint G ht B adj.symm
    have bound := card_le_card (union_subset (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=B))
      (inter_subset_right (s₁:=G.neighborFinset z) (s₂:=B)))
    change (mask G B x∪mask G B z).card≤B.card at bound
    rw [card_union_of_disjoint sep] at bound
    exact bound.trans (by simpa [B] using cap v)
  have rows := sum_le_sum (s:=J) row
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at rows
  have deg := sum_congr (s₁:=J) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at deg
  refine ⟨fun x => decide (x∈(B∪{h})∪J),?_⟩
  change _+4*(J.card*(mask G B z).card)≤_
  omega

#print axioms neighborhood_switch

/-- The neighbours of the hub cannot touch its leaves. Their degree deficits
therefore pay for the holes forced in the opposite root neighbourhood by
their common neighbours with either residual isolate. -/
theorem hub_overlap_charge (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ h z w : V, (∀ t∈R,t=h ∨ t=z ∨ t=w ∨ G.Adj h t) →
    let X := G.neighborFinset h∩A
    let H := G.neighborFinset h∩B
    let Z := G.neighborFinset z∩B
    let p := (X∩G.neighborFinset z).card
    p*((H∪Z).card-2)+(X.card-p)*(H.card-1)≤
      (∑ x∈X,(8-G.degree x))+(X∩G.neighborFinset w).card := by
  classical
  intro A B R h z w cover X H Z p
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  let hit (t x : V) : ℕ := if x∈G.neighborFinset t then 1 else 0
  have cut (x) (xm : x∈X) :
      (if x∈G.neighborFinset z then (H∪Z).card-2 else H.card-1)≤
        (8-G.degree x)+hit w x := by
    obtain ⟨hx,xa⟩ := mem_inter.mp xm
    have k : (mask G R x).card≤1+hit z x+hit w x := by
      let one (t : V) : Finset V := if x∈G.neighborFinset t then {t} else ∅
      have inn (t : V) (e : G.Adj x t) : t∈one t := by rw [show one t={t} from if_pos ((G.mem_neighborFinset _ _).mpr e.symm)]; exact mem_singleton_self _
      have sz (t : V) : (one t).card=hit t x := by
        by_cases e : x∈G.neighborFinset t
        · simp only [one,hit,if_pos e,card_singleton]
        · simp only [one,hit,if_neg e,card_empty]
      have sub : mask G R x⊆({h}∪one z)∪one w := by
        intro t tm
        obtain ⟨xt,tr⟩ := mem_inter.mp tm
        have e := (G.mem_neighborFinset _ _).mp xt
        rcases cover t tr with rfl|rfl|rfl|leaf
        · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
        · exact mem_union_left _ (mem_union_right _ (inn _ e))
        · exact mem_union_right _ (inn _ e)
        · exact (neighbor_independent G ht h x t hx ((G.mem_neighborFinset _ _).mpr leaf) e).elim
      have s := card_le_card sub
      have sz1 := card_union_le ({h}∪one z) (one w)
      have sz2 := card_union_le {h} (one z)
      rw [sz] at sz1; rw [sz,card_singleton] at sz2
      omega
    have zero : mask G A x=∅ := eq_empty_iff_forall_notMem.mpr fun _ ym =>
      neighbor_independent G ht u _ _ xa (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    have parts := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B ab,zero,card_empty,zero_add] at parts
    change (G.neighborFinset x∩univ).card=_ at parts
    rw [inter_univ,G.card_neighborFinset_eq_degree] at parts
    have away (t) (tx : x∈G.neighborFinset t) : G.neighborFinset t∩B⊆B\G.neighborFinset x := by
      intro y ym
      exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun xy =>
        neighbor_independent G ht t _ _ tx (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp xy)⟩
    have hc := card_sdiff_add_card_inter B (G.neighborFinset x)
    rw [inter_comm] at hc
    change _+(mask G B x).card=B.card at hc
    have bc : B.card≤8 := by simpa [B] using cap v
    by_cases e : x∈G.neighborFinset z
    · rw [if_pos e]
      have c := card_le_card (union_subset (away h hx) (away z e))
      change (H∪Z).card≤_ at c
      rw [show hit z x=1 from if_pos e] at k
      omega
    · rw [if_neg e]
      have c := card_le_card (away h hx)
      change H.card≤_ at c
      rw [show hit z x=0 from if_neg e] at k
      omega
  have both (t : V) : X.filter (fun x => x∈G.neighborFinset t)=X∩G.neighborFinset t := by ext; simp
  have rest : X.filter (fun x => x∉G.neighborFinset z)=X\G.neighborFinset z := by ext; simp
  have eq := card_sdiff_add_card_inter X (G.neighborFinset z)
  have diff : (X\G.neighborFinset z).card=X.card-p := by dsimp only [p]; omega
  have tally := sum_le_sum (s:=X) cut
  simpa only [sum_add_distrib,hit,sum_ite,sum_const,Nat.nsmul_eq_mul,both,rest,diff,p,
    mul_one,mul_zero,add_zero] using tally

#print axioms hub_overlap_charge

open private ComponentCut.orientation_lower from ComponentCut
open private HubStar.touches from HubStar

-- If the two isolates both split four and four, these are the minimum
-- deficits paid on the hub's two sides, after accounting for their overlap.
private def charge (a b p q : ℕ) := p*(b+4-q-2)+(a-p)*(b-1)
private def debit (a b p q r s : ℕ) :=
  max (charge a b p q-r) (charge a b r s-p)
private theorem balanced_bill (p r q s : ℕ) (hp : p≤1) (hr : r≤1)
    (hq : 1≤q ∧ q≤4) (hs : 1≤s ∧ s≤4) :
    5≤debit 1 4 p q r s+debit 4 1 q p s r := by
  exact (by decide : ∀ i j : Fin 2,∀ k l : Fin 5,1≤k.val → 1≤l.val →
    5≤debit 1 4 i k j l+debit 4 1 k i l j)
    ⟨p,by omega⟩ ⟨r,by omega⟩ ⟨q,by omega⟩ ⟨s,by omega⟩ hq.1 hs.1

set_option maxHeartbeats 1200000 in
/-- If a common nonneighbour has at least three neighbours among the six
and at least four on one root side, there is a cut with at most seventeen
monochromatic edges. The two root vertices may be exchanged. -/
theorem four_attachments_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → ∀ h∈R,3≤(G.neighborFinset h∩R).card → 4≤(G.neighborFinset h∩B).card →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six h hr three four
  by_contra bad
  let a (x : V) := mask G A x
  let b (x : V) := mask G B x
  let L := mask G R h
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have parts (x : V) : (a x).card+(b x).card+(mask G R x).card=G.degree x := by
    have eq := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B ab] at eq
    simpa only [a,b,mask,inter_univ,G.card_neighborFinset_eq_degree] using eq.symm
  change 3≤L.card at three
  change 4≤(b h).card at four
  have sizes : (a h).card=1 ∧ (b h).card=4 ∧ L.card=3 := by
    have pos := HubStar.touches G sat uv hr
    change 0<(a h).card at pos
    have hh := parts h
    change (a h).card+(b h).card+L.card=G.degree h at hh
    have := cap h; omega
  obtain ⟨z,zr,w,wr,zw,iz,iw⟩ := IsolateWidth.two_isolates_necessary G sat order mass cap uv six bad
  have outside (x : V) (iso : G.neighborFinset x∩R=∅) : x≠h ∧ x∉L := by
    constructor
    · rintro rfl
      change L=∅ at iso
      have := sizes.2.2
      rw [iso,card_empty] at this; omega
    · intro xm
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      exact notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,hr⟩ : h∈G.neighborFinset x∩R))
  obtain ⟨zh,zl⟩ := outside z iz
  obtain ⟨wh,wl⟩ := outside w iw
  have hl : h∉L := fun m => G.loopless.irrefl h ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have hzmem : h∉insert z (insert w L) := by simp only [mem_insert]; tauto
  have zwmem : z∉insert w L := by simp only [mem_insert]; tauto
  have cover : insert h (insert z (insert w L))=R := by
    apply eq_of_subset_of_card_le (insert_subset hr (insert_subset zr (insert_subset wr inter_subset_right)))
    change R.card≤(insert h (insert z (insert w L))).card
    rw [card_insert_of_notMem hzmem,card_insert_of_notMem zwmem,card_insert_of_notMem wl,sizes.2.2,six]
  have casesR (x : V) (xm : x∈R) : x=h ∨ x=z ∨ x=w ∨ x∈L := by
    simpa only [mem_insert] using (cover.symm ▸ xm : x∈insert h (insert z (insert w L)))
  have union7 (x y : V) (xr : x∈R) (yr : y∈R) : (b x∪b y).card≤7 := by
    have avoid (t : V) (tr : t∈R) : b t⊆B.erase u := by
      intro i im
      refine mem_erase.mpr ⟨?_,(mem_inter.mp im).2⟩
      rintro rfl
      exact (mem_compl.mp tr) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm))
    have h1 := card_le_card (union_subset (avoid x xr) (avoid y yr))
    have um : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
    rw [card_erase_of_mem um] at h1
    have bc : B.card≤8 := by simpa [B] using cap v
    omega
  have leaf (x : V) (xm : x∈L) : (b x).card≤3 := by
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    have le := union7 h x hr (mem_inter.mp xm).2
    rw [card_union_of_disjoint (mask_disjoint G sat.prop B adj),sizes.2.1] at le
    change 4+(b x).card≤7 at le
    omega
  let g (x : V) := decide (x=h ∨ ((x=z ∨ x=w) ∧ (a x).card≤(b x).card))
  have leafColor (x : V) (xm : x∈L) : g x=false := by
    have xh : x≠h := fun eq => hl (eq ▸ xm)
    have xz : x≠z := fun eq => zl (eq ▸ xm)
    have xw : x≠w := fun eq => wl (eq ▸ xm)
    simp [g,xh,xz,xw]
  have gh : g h=true := by simp [g]
  have off (x y : V) (iso : G.neighborFinset x∩R=∅) (yr : y∈R) (adj : G.Adj x y) : False :=
    notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,yr⟩ : y∈G.neighborFinset x∩R))
  have proper (x : V) (xr : x∈R) (y : V) (yr : y∈R) (e : G.Adj x y) : g x≠g y := by
    by_cases xh : x=h
    · subst x; rw [gh,leafColor y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,yr⟩)]; decide
    by_cases yh : y=h
    · subst y; rw [gh,leafColor x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,xr⟩)]; decide
    rcases casesR x xr with eq|rfl|rfl|xl
    · exact (xh eq).elim
    · exact (off _ _ iz yr e).elim
    · exact (off _ _ iw yr e).elim
    rcases casesR y yr with eq|rfl|rfl|yl
    · exact (yh eq).elim
    · exact (off _ _ iz xr e.symm).elim
    · exact (off _ _ iw xr e.symm).elim
    exact (neighbor_independent G sat.prop h _ _ (mem_inter.mp xl).1 (mem_inter.mp yl).1 e).elim
  let cost (x : V) := if g x then (a x).card else (b x).card
  have sumL := sum_le_sum (s:=L) (f:=cost) (g:=fun _ => 3) (fun x xm => by simpa [cost,leafColor x xm] using leaf x xm)
  rw [sum_const,sizes.2.2] at sumL
  have lo := ComponentCut.orientation_lower G sat.prop uv bad g proper
  change 18≤∑ x∈R,cost x at lo
  rw [←cover,sum_insert hzmem,sum_insert zwmem,sum_insert wl] at lo
  have ch : cost h=1 := by simp only [cost,gh,if_true,sizes.1]
  have cheap (x : V) (xh : x≠h) (iso : x=z ∨ x=w) : cost x=min (a x).card (b x).card := by
    simp [cost,g,xh,iso,Nat.min_def]
  rw [ch,cheap z zh (Or.inl rfl),cheap w wh (Or.inr rfl)] at lo
  have balanced : (a z).card=4 ∧ (b z).card=4 ∧ (a w).card=4 ∧ (b w).card=4 := by
    have az := parts z; have aw := parts w; have := cap z; have := cap w
    change (∑ x∈L,cost x)≤9 at sumL
    omega
  let p (x : V) := (a h∩a x).card
  let q (x : V) := (b h∩b x).card
  have pp (x : V) : p x≤1 := (card_le_card inter_subset_left).trans sizes.1.le
  have qq (x : V) (xr : x∈R) (bx : (b x).card=4) : 1≤q x ∧ q x≤4 := by
    have eq := card_union_add_card_inter (b h) (b x)
    have lim := union7 h x hr xr
    change _+q x=_ at eq
    rw [sizes.2.1,bx] at eq
    exact ⟨by omega,(card_le_card inter_subset_left).trans sizes.2.1.le⟩
  let d (x : V) := 8-G.degree x
  let da := ∑ x∈a h,d x
  let db := ∑ x∈b h,d x
  have bill (x y : V) (cov : ∀ t∈R,t=h ∨ t=x ∨ t=y ∨ G.Adj h t) (ax : (a x).card=4) (bx : (b x).card=4) :
      charge 1 4 (p x) (q x)≤da+p y ∧ charge 4 1 (q x) (p x)≤db+q y := by
    have u1 := hub_overlap_charge G sat.prop cap uv h x y cov
    have vu : (B∪A)ᶜ=R := by rw [union_comm]
    have u2 := hub_overlap_charge G sat.prop cap uv.symm h x y (fun t tm => cov t (vu ▸ tm))
    have compat (t : V) (S : Finset V) : (mask G S h)∩G.neighborFinset t=mask G S h∩mask G S t := by
      ext k; simp only [mask,mem_inter]; tauto
    change (a h∩G.neighborFinset x).card*((b h∪b x).card-2)+((a h).card-(a h∩G.neighborFinset x).card)*((b h).card-1)≤da+(a h∩G.neighborFinset y).card at u1
    change (b h∩G.neighborFinset x).card*((a h∪a x).card-2)+((b h).card-(b h∩G.neighborFinset x).card)*((a h).card-1)≤db+(b h∩G.neighborFinset y).card at u2
    have pa (t) : (a h∩G.neighborFinset t).card=p t := congrArg Finset.card (compat t A)
    have qb (t) : (b h∩G.neighborFinset t).card=q t := congrArg Finset.card (compat t B)
    simp only [pa] at u1
    simp only [qb] at u2
    have ua := card_union_add_card_inter (a h) (a x)
    have ub := card_union_add_card_inter (b h) (b x)
    change _+p x=_ at ua
    change _+q x=_ at ub
    rw [sizes.1,ax] at ua
    rw [sizes.2.1,bx] at ub
    change p x*((b h∪b x).card-2)+((a h).card-p x)*((b h).card-1)≤da+p y at u1
    change q x*((a h∪a x).card-2)+((b h).card-q x)*((a h).card-1)≤db+q y at u2
    rw [sizes.1,sizes.2.1,show (b h∪b x).card=4+4-q x by omega] at u1
    rw [sizes.1,sizes.2.1,show (a h∪a x).card=1+4-p x by omega] at u2
    exact ⟨u1,u2⟩
  have cz (t : V) (tr : t∈R) : t=h ∨ t=z ∨ t=w ∨ G.Adj h t :=
    (casesR t tr).imp_right (Or.imp_right (Or.imp_right fun l => (G.mem_neighborFinset _ _).mp (mem_inter.mp l).1))
  have bz := bill z w cz balanced.1 balanced.2.1
  have bw := bill w z (fun t tr => by have := cz t tr; tauto) balanced.2.2.1 balanced.2.2.2
  have heavy := balanced_bill (p z) (p w) (q z) (q w) (pp z) (pp w)
    (qq z zr balanced.2.1) (qq w wr balanced.2.2.2)
  unfold debit at heavy
  have dsep : Disjoint (a h) (b h) := ab.mono inter_subset_right inter_subset_right
  have dsum := sum_le_sum_of_subset (f:=d) (subset_univ (a h∪b h))
  rw [sum_union dsep] at dsum
  change da+db≤_ at dsum
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  change (∑ x,d x)+_= _ at total
  omega

#print axioms four_attachments_cut

end Erdos23AdjacentNine.ClawBudget
