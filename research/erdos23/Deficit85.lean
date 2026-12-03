import Nine85

/-! Deficient vertices in a putative 85-edge, maximum-degree-eight obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Deficit85
open private Independent mask mask_add internal_sum arc rectangle rectangle_union paired_rectangle orient_bipartite_blocks FiveHighParts.induced_volume neighbor_independent transfer from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private noncomputable abbrev N (v : V) := G.neighborFinset v
private noncomputable abbrev S := univ.filter fun v => ∀ w,N G w=N G v → w=v
private noncomputable abbrev F (Y : Finset V) := univ.filter fun v => N G v=Y

private theorem symN {x y : V} (h : x∈N G y) : y∈N G x :=
  (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm

private theorem sameSize {x y : V} (eq : N G x=N G y) : G.degree x=G.degree y :=
  (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg card eq).trans (G.card_neighborFinset_eq_degree y))

private theorem totalDeficit (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) : (∑ x,(8-G.degree x))=6 := by
  have h := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  simp only [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at h
  omega

private theorem fiberSum (R : Finset V) :
    (∑ Y∈R.image (N G),(R.filter fun x => N G x=Y).card)=R.card := by
  have eq := sum_fiberwise_of_maps_to (s:=R) (t:=R.image (N G)) (g:=N G)
    (fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using eq

private theorem clean_repeats (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ x,G.degree x≤8) (alpha : G.indepNum≤8) (x : V)
    (dx : G.degree x=8) (clean : ∀ y∈N G x,G.degree y=8) : x∉S G := by
  intro sx
  have dup := local_twin_class G ht (by decide : 0<8) cap
    (fun I h => (show G.IsIndepSet I from fun _ a _ b _ => h _ a _ b).card_le_indepNum.trans alpha) x dx clean
  have sub : F G (N G x)⊆{x} := fun _ h => mem_singleton.mpr ((mem_filter.mp sx).2 _ (mem_filter.mp h).2)
  have small := card_le_card sub
  change 3*8≤Fintype.card V+(F G (N G x)).card at dup
  rw [order] at dup; rw [card_singleton] at small; omega

private theorem singleton_profile (order : Fintype.card V=22)
    (types : 14≤(univ.image (N G)).card) :
    6≤(S G).card ∧ ((S G).card=6 →
      (∀ Y∈(S G)ᶜ.image (N G),((S G)ᶜ.filter fun x => N G x=Y).card=2) ∧
      ∀ x,2 ∣ (N G x\S G).card) := by
  classical
  let T := (S G)ᶜ
  let J := T.image (N G)
  let f (Y : Finset V) := (T.filter fun x => N G x=Y).card
  have close {x y} (tx : x∈T) (eq : N G y=N G x) : y∈T := by
    apply mem_compl.mpr; intro sy
    have e := (mem_filter.mp sy).2 x eq.symm
    exact mem_compl.mp tx (e ▸ sy)
  have two (Y) (hy : Y∈J) : 2≤f Y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have diff : ∃ y,N G y=N G x ∧ y≠x := by
      by_contra! no
      exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,no⟩)
    obtain ⟨y,eq,ne⟩ := diff
    have inc : ({y,x} : Finset V)⊆T.filter (fun v => N G v=N G x) := insert_subset
      (mem_filter.mpr ⟨close hx eq,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,rfl⟩))
    simpa only [card_pair ne] using card_le_card inc
  have count := fiberSum G T
  change (∑ Y∈J,f Y)=T.card at count
  have size : T.card+(S G).card=22 := by dsimp only [T]; rw [card_compl,order]; have h := card_le_univ (S G); rw [order] at h; omega
  have cover : univ.image (N G)=(S G).image (N G)∪J := by
    rw [←image_union,show S G∪T=univ from union_compl _]
  have lb := (card_union_le ((S G).image (N G)) J)
  rw [←cover] at lb
  have sc := card_image_le (s:=S G) (f:=N G)
  have mn := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul,count] at mn
  refine ⟨by omega,?_⟩
  intro six
  have pairs (Y) (hy : Y∈J) : f Y=2 := by
    have tail := sum_le_sum (s:=J.erase Y) (fun y h => two y (mem_erase.mp h).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hy] at tail
    have eq := sum_erase_add J f hy; rw [count] at eq
    have floor := two Y hy; omega
  refine ⟨pairs,?_⟩
  intro x
  let R := N G x\S G
  have rT : R⊆T := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have row (Y) (hy : Y∈R.image (N G)) : (R.filter fun y => N G y=Y).card=2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have eq : R.filter (fun y => N G y=N G v)=T.filter (fun y => N G y=N G v) := by
      apply Subset.antisymm (filter_subset_filter _ rT)
      intro y h
      obtain ⟨yt,same⟩ := mem_filter.mp h
      have xv : x∈N G v := symN G (mem_sdiff.mp hv).1
      have xy : x∈N G y := same.symm ▸ xv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨symN G xy,mem_compl.mp yt⟩,same⟩
    rw [eq]; exact pairs _ (mem_image_of_mem _ (rT hv))
  have eq := fiberSum G R
  rw [sum_congr rfl row,sum_const,Nat.nsmul_eq_mul] at eq
  change 2 ∣ R.card
  exact ⟨(R.image (N G)).card,by omega⟩

/-- Under the fourteen-neighbourhood hypothesis, the vertices of degree below
eight in an obstruction include two distinct neighbourhood types. -/
theorem distinct_low_types_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,G.degree a<8 ∧ G.degree b<8 ∧ G.neighborFinset a≠G.neighborFinset b := by
  classical
  by_contra! same
  let L := univ.filter fun i => G.degree i<8
  let δ (x : V) := 8-G.degree x
  have budget : (∑ x,δ x)=6 := totalDeficit G order mass cap
  have alpha := (Nine85.independence_in_obstruction_85 G ht order mass cap bad).le
  have full (x) (hx : x∉L) : G.degree x=8 := by
    have mx := cap x
    have no : ¬G.degree x<8 := fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  obtain ⟨l,hl⟩ : L.Nonempty := by
    by_contra empty
    have z : (∑ x,δ x)=0 := sum_eq_zero fun x _ => by simp [δ,full x (fun h => empty ⟨x,h⟩)]
    omega
  let D := N G l
  have common (x) (hx : x∈L) : N G x=D := same x l (mem_filter.mp hx).2 (mem_filter.mp hl).2
  have ds : D.card=G.degree l := G.card_neighborFinset_eq_degree l
  have low : D.card<8 := ds ▸ (mem_filter.mp hl).2
  have balance (x) : δ x=if x∈L then 8-D.card else 0 := by
    by_cases h : x∈L
    · simp [δ,h,sameSize G (common x h),ds]
    · simp [δ,h,full x h]
  rw [sum_congr rfl (fun x _ => balance x)] at budget
  simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul] at budget
  let X := (L∪D)ᶜ
  have sep : Disjoint L D := disjoint_left.mpr fun x hx hd =>
    G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (show x∈N G x from (common x hx).symm ▸ hd))
  have rel : X.card+(L.card+D.card)=22 := by
    have le := card_le_univ (L∪D); rw [order,card_union_of_disjoint sep] at le
    dsimp only [X]; rw [card_compl,order,card_union_of_disjoint sep]; omega
  have repeatRow {v} (hv : v∈X) : v∉S G := by
    have off := mem_compl.mp hv
    exact clean_repeats G ht order cap alpha v (full v (fun h => off (mem_union_left _ h)))
      (fun y hy => full y (fun yl => off (mem_union_right _ (show v∈D from common y yl ▸ symN G hy))))
  have close {v x} (hv : v∈X) (eq : N G x=N G v) : x∈X := by
    have off := mem_compl.mp hv
    apply mem_compl.mpr; intro h
    rcases mem_union.mp h with xl|xd
    · have u := sameSize G eq; rw [full v (fun z => off (mem_union_left _ z))] at u
      exact (mem_filter.mp xl).2.ne u
    · have lx := symN G (show x∈N G l from xd)
      have lv : l∈N G v := eq ▸ lx
      exact off (mem_union_right _ (show v∈D from symN G lv))
  have rep (Y) (hy : Y∈X.image (N G)) : 2≤(X.filter fun v => N G v=Y).card := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨x,eq,ne⟩ : ∃ x,N G x=N G v ∧ x≠v := by
      by_contra! no; exact repeatRow hv (mem_filter.mpr ⟨mem_univ _,no⟩)
    have inc : ({x,v} : Finset V)⊆X.filter (fun x => N G x=N G v) := insert_subset
      (mem_filter.mpr ⟨close hv eq,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,rfl⟩))
    simpa only [card_pair ne] using card_le_card inc
  have capX := sum_le_sum rep
  rw [sum_const,Nat.nsmul_eq_mul,fiberSum G X] at capX
  have sub : univ.image (N G)⊆insert D ((D.image (N G))∪X.image (N G)) := by
    intro Y h; obtain ⟨x,_,rfl⟩ := mem_image.mp h
    by_cases xl : x∈L
    · exact mem_insert.mpr (.inl (common x xl))
    by_cases xd : x∈D
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ xd))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr (fun h => (mem_union.mp h).elim xl xd) : x∈X)))
  have top := card_le_card sub
  have ins := card_insert_le D (D.image (N G)∪X.image (N G))
  have un := card_union_le (D.image (N G)) (X.image (N G))
  have im := card_image_le (s:=D) (f:=N G)
  change 14≤(univ.image (N G)).card at types
  rcases (show D.card=0 ∨ D.card=1 ∨ D.card=2 ∨ D.card=3 ∨ D.card=4 ∨ D.card=5 ∨ D.card=6 ∨ D.card=7 by omega) with h|h|h|h|h|h|h|h <;>
    rw [h] at budget rel <;> omega

/-- A singleton degree-eight row with a unique deficient neighbour l forces
a repeated row and an edge from l whose endpoint degrees sum to at most 13. -/
theorem exchange_obstruction_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card = 85)
    (cap : ∀ v, G.degree v ≤ 8) {x l : V} (dx : G.degree x = 8)
    (lx : l ∈ G.neighborFinset x) (full : ∀ j ∈ (G.neighborFinset x).erase l, G.degree j = 8)
    (unique : ∀ v, G.neighborFinset v = G.neighborFinset x → v = x)
    (bad : ¬ ∃ c : V → Bool, lossOn G univ c ≤ 34) :
    ∃ z, G.Adj l z ∧ G.neighborFinset z ∩ G.neighborFinset x = {l} ∧
      G.degree l + G.degree z ≤ 13 ∧
      2 ≤ (univ.filter fun v => G.neighborFinset v = insert z ((G.neighborFinset x).erase l)).card := by
  classical
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  obtain ⟨z,za,lz,many⟩ := seven_neighbor_exchange G sat order cap alpha dx lx full unique
  let A := G.neighborFinset x
  let Q := A.erase l
  let P := univ.filter fun v => G.neighborFinset v = insert z Q
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < P.card by change 2 ≤ P.card at many; omega)
  have ey : G.neighborFinset y = insert z Q := (mem_filter.mp hy).2
  have zy : z ∈ G.neighborFinset y := ey ▸ mem_insert_self _ _
  have common : G.neighborFinset z ∩ A = {l} := by
    apply Subset.antisymm
    · intro q h
      by_contra no
      have ql : q ≠ l := fun eq => no (mem_singleton.mpr eq)
      have qy : q ∈ G.neighborFinset y := ey ▸ mem_insert_of_mem (mem_erase.mpr ⟨ql,(mem_inter.mp h).2⟩)
      exact neighbor_independent G sat.prop y z q zy qy ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr lz.symm,lx⟩)
  have cut := transfer G A {z} (Finset.disjoint_left.mpr (fun _ h k => za (mem_singleton.mp k ▸ h)))
    (fun a ha b hb => neighbor_independent G sat.prop x a b ha hb)
    (fun a ha b hb => by simpa only [mem_singleton.mp ha,mem_singleton.mp hb] using G.loopless.irrefl z)
  have maskOne : (mask G A z).card = 1 := by change (G.neighborFinset z ∩ A).card = 1; rw [common,card_singleton]
  have degSum := sum_erase_add A (fun v => G.degree v) lx
  have seven : Q.card = 7 := by
    change (A.erase l).card = 7; rw [card_erase_of_mem lx,G.card_neighborFinset_eq_degree,dx]
  have row : (∑ j ∈ A.erase l, G.degree j) = 56 := by
    rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul]; change Q.card * 8 = 56; rw [seven]
  rw [row] at degSum
  rw [sum_singleton,sum_singleton,maskOne,mass,← degSum] at cut
  have gap : 34 < lossOn G univ (fun v => decide (v ∈ A ∪ {z})) :=
    Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  exact ⟨z,lz,common,by omega,many⟩

private theorem no_proper_containment (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {l m : V} (incl : N G l⊆N G m) : N G l=N G m := by
  classical
  apply Subset.antisymm incl
  intro x xm
  by_contra no
  have lx : l≠x := by
    intro e; subst x
    have ml := symN G xm
    exact G.loopless.irrefl m ((G.mem_neighborFinset _ _).mp (incl ml))
  obtain ⟨s,il,ix,cl,cx⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat lx
    (fun adj => no ((G.mem_neighborFinset _ _).mpr adj))
  have one : s.card=1 := by have k := cl.2; rw [card_insert_of_notMem il] at k; omega
  obtain ⟨y,rfl⟩ := card_eq_one.mp one
  have ly : y∈N G l := (G.mem_neighborFinset _ _).mpr (cl.1 (by simp) (by simp) (by simpa using il))
  have xy : G.Adj x y := cx.1 (by simp) (by simp) (by simpa using ix)
  exact neighbor_independent G sat.prop m x y xm (incl ly) xy

/-- If only two vertices have degree below eight, with one of degree at most
four and the other at least six, seventeen deletions suffice. -/
theorem two_low_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (l m : V) (dl : G.degree l≤4) (dm : 6≤G.degree m) (low : G.degree m<8)
    (others : ∀ y,y≠l → y≠m → G.degree y=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  obtain ⟨six,even⟩ := singleton_profile G order types
  have lm : l≠m := by intro eq; subst m; omega
  let B := N G l
  let Y := S G\{l,m}
  let A := Y\B
  have bs : B.card=G.degree l := G.card_neighborFinset_eq_degree l
  have sing (x) (hx : x∈Y) : x∈S G := (mem_sdiff.mp hx).1
  have high (x) (hx : x∈Y) : G.degree x=8 := by
    have no := (mem_sdiff.mp hx).2
    exact others x (fun e => no (mem_insert.mpr (.inl e))) (fun e => no (mem_insert_of_mem (mem_singleton.mpr e)))
  have size : (S G).card≤Y.card+2 := by
    have eq := card_sdiff_add_card_inter (S G) ({l,m} : Finset V)
    have h := card_le_card (show S G∩{l,m}⊆({l,m}:Finset V) from inter_subset_right)
    rw [card_pair lm] at h; change Y.card+_=_ at eq; omega
  have y4 : 4≤Y.card := by omega
  let E (x : V) := insert l ((N G x).erase m)
  let C (x : V) := F G (E x)
  have link (x) (hx : x∈A) : m∈N G x := by
    have h := mem_sdiff.mp hx
    by_contra no
    exact clean_repeats G sat.prop order cap alpha x (high x h.1)
      (fun y hy => others y (fun e => h.2 (symN G (e ▸ hy))) (fun e => no (e ▸ hy))) (sing x h.1)
  have swapped (x) (hx : x∈A) : m∈B ∧ 2≤(C x).card := by
    have h := mem_sdiff.mp hx
    obtain ⟨z,adj,_,lim,pair⟩ := exchange_obstruction_85 G sat order mass cap (high x h.1) (link x hx)
      (fun y hy => others y (fun e => h.2 (symN G (e ▸ mem_of_mem_erase hy))) (mem_erase.mp hy).1)
      ((mem_filter.mp (sing x h.1)).2) bad
    have eq : z=l := by
      by_contra ne
      have degree := others z ne adj.ne.symm
      omega
    subst z
    exact ⟨(G.mem_neighborFinset _ _).mpr adj.symm,pair⟩
  have slots (x) (hx : x∈A) : C x⊆B.erase m := by
    intro v hv
    have eq : N G v=E x := (mem_filter.mp hv).2
    have lb : l∈N G v := eq ▸ mem_insert_self _ _
    refine mem_erase.mpr ⟨?_,symN G lb⟩
    intro e; subst v
    have xm := symN G (link x hx)
    have xold : x∈E x := eq ▸ xm
    rcases mem_insert.mp xold with xl|self
    · have deg := high x (mem_sdiff.mp hx).1; subst x; omega
    · exact G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase self))
  have split (x y) (hx : x∈A) (hy : y∈A) (ne : x≠y) : Disjoint (C x) (C y) := by
    apply Finset.disjoint_left.mpr
    intro v vx vy
    have eq : E x=E y := (mem_filter.mp vx).2.symm.trans (mem_filter.mp vy).2
    have erase (u) (hu : u∈A) : (E u).erase l=(N G u).erase m := by
      apply erase_insert
      intro h
      exact (mem_sdiff.mp hu).2 (symN G (mem_of_mem_erase h))
    have same := congrArg (fun t : Finset V => t.erase l) eq
    rw [erase x hx,erase y hy] at same
    have back := congrArg (insert m) same
    rw [insert_erase (link x hx),insert_erase (link y hy)] at back
    exact ne ((mem_filter.mp (sing x (mem_sdiff.mp hx).1)).2 y back.symm).symm
  have a1 : A.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy; by_contra ne
    have h := card_le_card (union_subset (slots x hx) (slots y hy))
    rw [card_union_of_disjoint (split x y hx hy ne),card_erase_of_mem (swapped x hx).1,bs] at h
    have u := (swapped x hx).2; have v := (swapped y hy).2; omega
  have yb : Y⊆B := by
    intro x hx; by_contra out
    have ax : x∈A := mem_sdiff.mpr ⟨hx,out⟩
    have dis : Disjoint (Y∩B) (C x) := by
      apply Finset.disjoint_left.mpr
      intro v vy vc
      have only := (mem_filter.mp (sing v (mem_inter.mp vy).1)).2
      have eq : N G v=E x := (mem_filter.mp vc).2
      have sub : C x⊆{v} := fun z hz => mem_singleton.mpr (only z ((mem_filter.mp hz).2.trans eq.symm))
      have bound := card_le_card sub; rw [card_singleton] at bound
      have big := (swapped x ax).2; omega
    have lim := card_le_card (union_subset (show Y∩B⊆B from inter_subset_right) ((slots x ax).trans (erase_subset _ _)))
    rw [card_union_of_disjoint dis,bs] at lim
    have count := card_sdiff_add_card_inter Y B
    change A.card+_=Y.card at count
    have big := (swapped x ax).2; omega
  have bound := card_le_card yb
  have eq : Y=B := eq_of_subset_of_card_le yb (by omega)
  have s6 : (S G).card=6 := by omega
  have all (v) (sv : v∈S G) : v=l ∨ v=m ∨ v∈B := by
    by_cases e : v=l; · exact .inl e
    by_cases f : v=m; · exact .inr (.inl f)
    exact .inr (.inr (yb (mem_sdiff.mpr ⟨sv,by simp [e,f]⟩)))
  have incl : N G l⊆N G m := by
    intro v vb; by_contra no
    have deg := high v (eq.symm ▸ vb)
    have small : N G v∩S G⊆{l} := by
      intro u h
      rcases all u (mem_inter.mp h).2 with e|e|ub
      · exact mem_singleton.mpr e
      · exact False.elim (no (symN G (e ▸ (mem_inter.mp h).1)))
      · exact False.elim (neighbor_independent G sat.prop l v u vb ub ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
    have val : (N G v∩S G).card≤1 := (card_le_card small).trans_eq (card_singleton _)
    have eq' := card_sdiff_add_card_inter (N G v) (S G)
    rw [show (N G v).card=8 from (G.card_neighborFinset_eq_degree _).trans deg] at eq'
    -- The bound one becomes equality once l itself is known to be a singleton.
    have sub : S G⊆insert m (insert l Y) := by
      intro z h; rcases all z h with e|e|hz
      · exact mem_insert_of_mem (mem_insert.mpr (.inl e))
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (mem_insert_of_mem (eq.symm ▸ hz))
    have ls : l∈S G := by
      have h := eq_of_subset_of_card_le sub (by
        have a := card_insert_le m (insert l Y); have b := card_insert_le l Y; omega)
      rw [h]; simp
    have pos := card_pos.mpr (show (N G v∩S G).Nonempty from ⟨l,mem_inter.mpr ⟨symN G vb,ls⟩⟩)
    obtain ⟨k,hk⟩ := (even s6).2 v
    omega
  have endEq := sameSize G (no_proper_containment G sat incl)
  omega

/-- In an obstruction every vertex has degree at least four. A vertex of
degree four forces exactly two vertices of degree seven; all other vertices
have degree eight. -/
theorem low_degree_frontier_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ x,4≤G.degree x) ∧ ∀ l,G.degree l=4 → ∃ m n,m≠n ∧ G.degree m=7 ∧ G.degree n=7 ∧
      ∀ y,y≠l → y≠m → y≠n → G.degree y=8 := by
  classical
  let δ (x : V) := 8-G.degree x
  have budget : (∑ x,δ x)=6 := totalDeficit G order mass cap
  obtain ⟨a,b,da,db,ab⟩ := distinct_low_types_85 G sat.prop order mass cap types bad
  have plan (l) (dl : G.degree l≤4) : G.degree l=4 ∧ ∃ m n,m≠n ∧ G.degree m=7 ∧ G.degree n=7 ∧
      ∀ y,y≠l → y≠m → y≠n → G.degree y=8 := by
    obtain ⟨m,ml,dm⟩ : ∃ m,m≠l ∧ G.degree m<8 := by
      by_cases al : a=l
      · exact ⟨b,fun e => ab (congrArg (N G) (al.trans e.symm)),db⟩
      · exact ⟨a,al,da⟩
    let X := univ.erase l
    let Y := X.erase m
    have xm : m∈X := mem_erase.mpr ⟨ml,mem_univ _⟩
    have h := sum_erase_add univ δ (mem_univ l)
    rw [budget] at h; change (∑ x∈X,δ x)+δ l=6 at h
    have j : (∑ x∈Y,δ x)+δ m=∑ x∈X,δ x := sum_erase_add X δ xm
    have dl4 : 4≤δ l := by dsimp [δ]; omega
    have dm1 : 1≤δ m := by dsimp [δ]; omega
    have dm6 : 6≤G.degree m := by change _+(8-G.degree m)=_ at j; omega
    obtain ⟨n,ny,dn⟩ : ∃ n∈Y,G.degree n<8 := by
      by_contra! none
      apply bad
      exact two_low_cut_85 G sat order mass cap types l m dl dm6 dm (fun y yl ym =>
        le_antisymm (cap _) (none y (mem_erase.mpr ⟨ym,mem_erase.mpr ⟨yl,mem_univ _⟩⟩)))
    have eq := sum_erase_add Y δ ny
    have n1 : 1≤δ n := by dsimp [δ]; omega
    have tails : (∑ x∈Y.erase n,δ x)=0 := by omega
    have ns : δ n=1 := by omega
    have ms : δ m=1 := by omega
    have ls : δ l=4 := by omega
    dsimp only [δ] at ns ms ls
    refine ⟨by omega,m,n,(mem_erase.mp ny).1.symm,by omega,by omega,?_⟩
    intro y yl ym yn
    have hY : y∈Y.erase n := mem_erase.mpr ⟨yn,mem_erase.mpr ⟨ym,mem_erase.mpr ⟨yl,mem_univ _⟩⟩⟩
    have z := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) hY
    rw [tails] at z; dsimp only [δ] at z; have := cap y; omega
  refine ⟨fun x => ?_,fun l dl => (plan l dl.le).2⟩
  by_contra! small
  exact small.ne (plan x small.le).1

private theorem small_odd_split (ht : G.CliqueFree 3) (L : Finset V) (six : L.card=6)
    (odd : ∀ y∈L,¬2∣(N G y∩L).card) (big : 6<(∑ y∈L,(N G y∩L).card)) :
    ∃ B⊆L,Independent G B ∧ Independent G (L\B) := by
  classical
  obtain ⟨x,xl,deg⟩ : ∃ x∈L,3≤(N G x∩L).card := by
    by_contra! few
    have h := sum_le_sum (s:=L) (fun y hy => show (N G y∩L).card≤1 by
      have e := odd y hy; have f := few y hy
      by_contra! two; apply e; exact ⟨1,by omega⟩)
    simp [six] at h; omega
  let D := N G x∩L
  let R := (L\D).erase x
  have dt : D⊆L := inter_subset_right
  have xd : x∉D := fun h => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have xld : x∈L\D := mem_sdiff.mpr ⟨xl,xd⟩
  have size : R.card≤2 := by
    dsimp only [R]; rw [card_erase_of_mem xld,card_sdiff_of_subset dt,six]; change 3≤D.card at deg; omega
  have id' : Independent G D := fun u hu v hv => neighbor_independent G ht x u v (mem_inter.mp hu).1 (mem_inter.mp hv).1
  by_cases ind : Independent G (L\D)
  · exact ⟨D,dt,id',ind⟩
  unfold Independent at ind
  push Not at ind
  obtain ⟨u,hu,v,hv,adj⟩ := ind
  have far {u v} (hu : u∈L\D) (hv : v∈L\D) (uv : G.Adj u v) : u≠x := by
    intro eq; subst u
    exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,(mem_sdiff.mp hv).1⟩)
  have ux := far hu hv adj
  have vx := far hv hu adj.symm
  have ur : u∈R := mem_erase.mpr ⟨ux,hu⟩
  have vr : v∈R := mem_erase.mpr ⟨vx,hv⟩
  have eqR : ({u,v} : Finset V)=R := eq_of_subset_of_card_le (insert_subset ur (singleton_subset_iff.mpr vr)) (by rw [card_pair adj.ne]; exact size)
  have whereL (w) (hw : w∈L) : w∈D ∨ w=x ∨ w=u ∨ w=v := by
    by_cases hd : w∈D; · exact .inl hd
    by_cases eq : w=x; · exact .inr (.inl eq)
    have mem : w∈R := mem_erase.mpr ⟨eq,mem_sdiff.mpr ⟨hw,hd⟩⟩
    rw [←eqR] at mem; simpa [hd,eq] using mem
  have free (y) (hy : y∈D) : ¬G.Adj u y := by
    intro uy
    have vy : ¬G.Adj v y := fun e => neighbor_independent G ht y u v ((G.mem_neighborFinset _ _).mpr uy.symm) ((G.mem_neighborFinset _ _).mpr e.symm) adj
    have pair : N G y∩L={x,u} := by
      ext z
      constructor
      · intro hz
        rcases whereL z (mem_inter.mp hz).2 with dz|eq|eq|eq
        · exact False.elim (id' y hy z dz ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1))
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert_of_mem (mem_singleton.mpr eq)
        · subst z; exact False.elim (vy ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm)
      · intro hz
        rcases mem_insert.mp hz with eq|eq
        · subst z; exact mem_inter.mpr ⟨symN G (mem_inter.mp hy).1,xl⟩
        · obtain rfl := mem_singleton.mp eq
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uy.symm,(mem_sdiff.mp hu).1⟩
    have no := odd y (dt hy); rw [pair,card_pair ux.symm] at no; exact no (dvd_refl _)
  refine ⟨insert u D,insert_subset (mem_sdiff.mp hu).1 dt,?_,?_⟩
  · intro y hy z hz e
    rcases mem_insert.mp hy with eq|yd
    · subst y; rcases mem_insert.mp hz with eq|zd
      · exact e.ne eq.symm
      · exact free z zd e
    · rcases mem_insert.mp hz with eq|zd
      · subst z; exact free y yd e.symm
      · exact id' y yd z zd e
  · intro y hy z hz e
    have which (i) (h : i∈L\insert u D) : i=x ∨ i=v := by
      obtain ⟨il,no⟩ := mem_sdiff.mp h
      rcases whereL i il with di|eq|eq|eq
      · exact False.elim (no (mem_insert_of_mem di))
      · exact .inl eq
      · exact False.elim (no (mem_insert.mpr (.inl eq)))
      · exact .inr eq
    have nox : ¬G.Adj x v := fun adj => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,(mem_sdiff.mp hv).1⟩)
    rcases which y hy with rfl|rfl <;> rcases which z hz with rfl|rfl
    · exact G.loopless.irrefl _ e
    · exact nox e
    · exact nox e.symm
    · exact G.loopless.irrefl _ e

private noncomputable abbrev edges (T : Finset V) := (G.induce (T : Set V)).edgeFinset.card

private theorem rectangle_eq (T : Finset V) : rectangle G T T=2*edges G T := by
  classical
  have row (x) : (∑ y∈T,arc G x y)=(N G x∩T).card := by
    simp only [arc,sum_boole,Nat.cast_id]
    congr 1; ext z; simp [and_comm]
  exact (sum_congr rfl (fun x _ => row x)).trans (FiveHighParts.induced_volume G T)

/-- When every degree-eight vertex has a twin, the low vertices form a
bipartite graph on six vertices; the two induced edge counts are forced. -/
theorem paired_high_shape_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x) :
    let L := univ.filter fun x => G.degree x<8
    L.card=6 ∧ (∀ x∈L,G.degree x=7) ∧
      (∃ B⊆L,(∀ i∈B,∀ j∈B,¬G.Adj i j) ∧ (∀ i∈L\B,∀ j∈L\B,¬G.Adj i j)) ∧
      (((G.induce (L : Set V)).edgeFinset.card=5 ∧ (G.induce ((Lᶜ : Finset V) : Set V)).edgeFinset.card=48) ∨
       ((G.induce (L : Set V)).edgeFinset.card=9 ∧ (G.induce ((Lᶜ : Finset V) : Set V)).edgeFinset.card=52)) := by
  classical
  intro L
  let δ (x : V) := 8-G.degree x
  have budget : (∑ x,δ x)=6 := totalDeficit G order mass cap
  obtain ⟨many,pair⟩ := singleton_profile G order types
  have sub : S G⊆L := by
    intro x sx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! full
    obtain ⟨y,ne,eq⟩ := twins x (le_antisymm (cap x) full)
    exact ne ((mem_filter.mp sx).2 y eq)
  have one (x) (hx : x∈L) : 1≤δ x := by have d := (mem_filter.mp hx).2; change 1≤8-G.degree x; omega
  have lb := sum_le_sum one
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at lb
  have lim := sum_le_sum_of_subset (f:=δ) (subset_univ L)
  have ss := card_le_card sub
  have size : L.card=6 := by omega
  have eq : S G=L := eq_of_subset_of_card_le sub (by omega)
  have p := pair (by omega)
  rw [eq] at p
  have deg7 (x) (hx : x∈L) : G.degree x=7 := by
    have tail := sum_le_sum (s:=L.erase x) (fun y h => one y (mem_of_mem_erase h))
    rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hx,size] at tail
    have cut := sum_erase_add L δ hx
    have lo := (mem_filter.mp hx).2
    change _+(8-G.degree x)=_ at cut; omega
  have deg8 (x) (hx : x∈Lᶜ) : G.degree x=8 := by
    have mx := cap x
    have no : ¬G.degree x<8 := fun e => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  have hs : Lᶜ.card=16 := by rw [card_compl,order,size]
  let e := edges G L
  let h := edges G Lᶜ
  have vol := FiveHighParts.induced_volume G L; change (∑ x∈L,(N G x∩L).card)=2*e at vol
  have big := ((G.cliqueFree_induce_iff (L : Set V) 3).mpr ht.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (L : Set V)=6 from (Fintype.card_coe L).trans size] at big
  change e≤9 at big
  have odd (x) (hx : x∈L) : ¬2∣(N G x∩L).card := by
    obtain ⟨k,hk⟩ := p.2 x
    have z := card_sdiff_add_card_inter (N G x) L
    rw [G.card_neighborFinset_eq_degree,deg7 x hx] at z
    intro ⟨n,hn⟩; omega
  have positive := sum_le_sum (s:=L) (fun x hx => show 1≤(N G x∩L).card by
    have no := odd x hx; by_contra! zero; apply no; exact ⟨0,by omega⟩)
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,size,vol] at positive
  have div := paired_rectangle G Lᶜ p.1; rw [rectangle_eq] at div
  obtain ⟨k,hk⟩ := div; change 2*h=8*k at hk
  have balance (T : Finset V) : (∑ x∈T,G.degree x)=(∑ x∈T,(mask G T x).card)+(∑ x∈T,(mask G Tᶜ x).card) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro x _
    have z := mask_add G x T Tᶜ disjoint_compl_right
    rwa [union_compl,show (mask G univ x).card=G.degree x by simp [mask]] at z
  have smallSide := balance L
  rw [sum_congr rfl deg7,sum_const,Nat.nsmul_eq_mul,size] at smallSide
  have largeSide := balance Lᶜ
  rw [compl_compl,sum_congr rfl deg8,sum_const,Nat.nsmul_eq_mul,hs,internal_sum G Lᶜ L] at largeSide
  have highVol : (∑ x∈Lᶜ,(mask G Lᶜ x).card)=2*h := FiveHighParts.induced_volume G Lᶜ
  rw [show (∑ x∈L,(mask G L x).card)=2*e from vol] at smallSide
  rw [highVol] at largeSide
  rcases (show (e=5 ∧ h=48) ∨ (e=9 ∧ h=52) by omega) with shape|shape
  all_goals
    refine ⟨size,deg7,small_odd_split G ht L size odd (by omega),?_⟩
  · exact .inl shape
  · exact .inr shape

/-- If the high vertices are paired and their induced graph is bipartite,
a bipartition of the full graph loses at most sixteen undirected edges. -/
theorem paired_high_bipartite_cut_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (bip : let H := (univ.filter fun x => G.degree x<8)ᶜ
           ∃ A⊆H,(∀ i∈A,∀ j∈A,¬G.Adj i j) ∧ (∀ i∈H\A,∀ j∈H\A,¬G.Adj i j)) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  let L := univ.filter fun x => G.degree x<8
  obtain ⟨six,deg,⟨B,bl,ib,iq⟩,shape⟩ := paired_high_shape_85 G ht order mass cap types twins
  obtain ⟨A,ah,ia,ir⟩ := bip
  change B⊆L at bl; change A⊆Lᶜ at ah
  have hcov : A∪(Lᶜ\A)=Lᶜ := union_sdiff_of_subset ah
  have lcov : B∪(L\B)=L := union_sdiff_of_subset bl
  have sep : Disjoint (A∪(Lᶜ\A)) (B∪(L\B)) := by rw [hcov,lcov]; exact disjoint_compl_left
  have cov : (A∪(Lᶜ\A))∪(B∪(L\B))=univ := by rw [hcov,lcov,union_comm,union_compl]
  obtain ⟨c,k,val,lim⟩ := orient_bipartite_blocks G A (Lᶜ\A) B (L\B)
    sdiff_disjoint.symm sdiff_disjoint.symm sep cov ia ir ib iq
  rw [lcov,hcov] at lim
  have row (x) (hx : x∈L) : (mask G L x).card+(mask G Lᶜ x).card=7 := by
    have m := mask_add G x L Lᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ x).card=G.degree x by simp [mask],deg x hx] at m; exact m.symm
  have h := sum_congr (s₁:=L) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show L.card=6 from six] at h
  have v : (∑ x∈L,(mask G L x).card)=2*edges G L := FiveHighParts.induced_volume G L
  have lo : 5≤edges G L := shape.elim (fun z => z.1.ge) (fun z => (show 5≤9 by decide).trans z.1.ge)
  exact ⟨c,by omega⟩

#print axioms distinct_low_types_85
#print axioms exchange_obstruction_85
#print axioms two_low_cut_85
#print axioms low_degree_frontier_85
#print axioms paired_high_shape_85
#print axioms paired_high_bipartite_cut_85
end Erdos23AdjacentNine.Deficit85
