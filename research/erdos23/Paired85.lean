import Deficit85

/-! Paired degree-eight vertices at 85 edges in maximal triangle-free graphs. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Paired85
open private Independent mask mask_add internal_sum volume_union independent_zero neighbor_independent
  FiveHighParts.induced_volume orient_bipartite_blocks from AdjacentNine
open private singleton_profile clean_repeats S from Deficit85

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem pair_data (L : Finset V) (ls : L.card=6) (order : Fintype.card V=22)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (full : ∀ x∈Lᶜ,G.degree x=8) :
    (∀ Y∈Lᶜ.image (fun i => G.neighborFinset i),
      (Lᶜ.filter fun v => G.neighborFinset v=Y).card=2) ∧
    ∀ x,2 ∣ (G.neighborFinset x\L).card := by
  classical
  have sub : S G⊆L := by
    intro x sx
    by_contra nx
    obtain ⟨y,ne,eq⟩ := twins x (full x (mem_compl.mpr nx))
    exact ne ((mem_filter.mp sx).2 y eq)
  obtain ⟨lb,profile⟩ := singleton_profile G order types
  have sl := eq_of_subset_of_card_le sub (ls ▸ lb)
  have eq6 : (S G).card=6 := sl ▸ ls
  obtain ⟨pairs,parity⟩ := profile eq6
  rw [sl] at pairs parity
  exact ⟨pairs,parity⟩

private theorem opposite_trace (ht : G.CliqueFree 3) (L P : Finset V) (pl : P⊆L)
    (six : L.card=6) (ip : Independent G P) (iq : Independent G (L\P))
    (nine : (∑ x∈L,(mask G L x).card)=18) (x : V) : (mask G L x).card≤3 := by
  classical
  let Q := L\P
  have cov : P∪Q=L := union_sdiff_of_subset pl
  have dis : Disjoint P Q := sdiff_disjoint.symm
  have sizes := card_union_of_disjoint dis
  rw [cov,six] at sizes
  have hv := volume_union G P Q dis
  rw [cov,nine,independent_zero G P ip,independent_zero G Q iq] at hv
  have bound (v : V) : (mask G P v).card≤P.card := card_le_card inter_subset_right
  have max := sum_le_sum (s:=Q) (fun y _ => bound y)
  rw [sum_const,Nat.nsmul_eq_mul] at max
  have side : P.card=3 ∧ Q.card=3 := by
    generalize hp : P.card=p at *; generalize hq : Q.card=q at *
    have hp6 : p≤6 := by omega
    interval_cases p <;> omega
  have complete (v) (hvq : v∈Q) : mask G P v=P := by
    apply eq_of_subset_of_card_le inter_subset_right
    have tail := sum_le_sum (s:=Q.erase v) (fun y _ => bound y)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hvq,side.1,side.2] at tail
    have add := sum_erase_add Q (fun y => (mask G P y).card) hvq
    change P.card≤(mask G P v).card
    rw [side.1]; omega
  by_cases hit : (mask G Q x).Nonempty
  · obtain ⟨v,hv⟩ := hit
    have vp := complete v (mem_inter.mp hv).2
    have inc : mask G L x⊆Q := by
      intro y hy
      refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
      intro yp
      have yv : y∈mask G P v := vp.symm ▸ yp
      exact neighbor_independent G ht x v y (mem_inter.mp hv).1 (mem_inter.mp hy).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp yv).1)
    exact (card_le_card inc).trans_eq side.2
  · have add := mask_add G x P Q dis
    rw [cov,not_nonempty_iff_eq_empty.mp hit,card_empty,add_zero] at add
    exact add.le.trans ((bound x).trans_eq side.1)

private theorem disjoint_eight_rows (H P R : Finset V) (sixteen : H.card=16)
    (pt : P⊆H) (rt : R⊆H) (ps : P.card=8) (rs : R.card=8)
    (ip : Independent G P) (ir : Independent G R) (ne : P≠R)
    (floor : ∀ z∈H,6≤(mask G H z).card)
    (vol : (∑ z∈H,(mask G H z).card)=104) : Disjoint P R := by
  classical
  let U := P∪R
  let D := R\P
  let O := H\U
  let j := (P∩R).card
  have uh : U⊆H := union_subset pt rt
  have cov : U∪O=H := union_sdiff_of_subset uh
  have dis : Disjoint U O := sdiff_disjoint.symm
  have cu := card_union_add_card_inter P R
  change U.card+j=P.card+R.card at cu
  have os : O.card=j := by dsimp [O]; rw [card_sdiff_of_subset uh,sixteen]; omega
  have ds : D.card=8-j := by
    have t := card_sdiff_add_card_inter R P; rw [inter_comm R P] at t
    change D.card+j=R.card at t; omega
  have bs : (P\R).card=8-j := by
    have t := card_sdiff_add_card_inter P R; change _+j=P.card at t; omega
  have cap (x) (hx : x∈D) : (mask G P x).card≤8-j := by
    rw [←bs]; apply card_le_card
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun yr =>
      ir x (mem_sdiff.mp hx).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
  have pd : P∪D=U := by ext y; simp only [U,D,mem_union,mem_sdiff]; tauto
  have di : Independent G D := fun _ h _ k => ir _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1
  have inner := volume_union G P D (show Disjoint P D from sdiff_disjoint.symm)
  rw [pd,independent_zero G P ip,independent_zero G D di] at inner
  have box := sum_le_sum cap
  rw [sum_const,Nat.nsmul_eq_mul,ds] at box
  have out := volume_union G U O dis
  rw [cov,vol] at out
  have total := sum_union (f:=fun z => (mask G H z).card) dis
  rw [cov,vol] at total
  have lower := sum_le_sum (s:=U) (fun z hz => floor z (uh hz))
  rw [sum_const,Nat.nsmul_eq_mul] at lower
  have od : (∑ z∈O,(mask G H z).card)=(∑ z∈O,(mask G U z).card)+(∑ z∈O,(mask G O z).card) := by
    conv_lhs => rw [←cov]
    simp only [mask_add G _ U O dis,sum_add_distrib]
  have lim : 52≤(8-j)*(8-j)+6*j+8 := by omega
  apply Finset.disjoint_left.mpr; intro z zp zr
  have inc : mask G H z⊆O := by
    intro y hy
    have a := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun t => (mem_union.mp t).elim
      (fun yp => ip z zp y yp a) (fun yr => ir z zr y yr a)⟩
  have high := (floor z (pt zp)).trans (card_le_card inc); rw [os] at high
  have top : j<8 := by
    by_contra! h
    have eqp : P∩R=P := eq_of_subset_of_card_le inter_subset_left (by change P.card≤j; omega)
    have eqr : P∩R=R := eq_of_subset_of_card_le inter_subset_right (by change R.card≤j; omega)
    exact ne (eqp.symm.trans eqr)
  rcases (show j=6 ∨ j=7 by omega) with eq|eq <;> rw [eq] at lim <;> contradiction

/-- When the six deficient vertices span nine edges, the sixteen degree-eight
vertices split into two independent sets of eight. -/
theorem paired_nine_bipartition_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (nine : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=9) :
    let H := (univ.filter fun x => G.degree x<8)ᶜ
    ∃ A⊆H,A.card=8 ∧ (H\A).card=8 ∧ (∀ i∈A,∀ j∈A,¬G.Adj i j) ∧
      (∀ i∈H\A,∀ j∈H\A,¬G.Adj i j) := by
  classical
  let L := univ.filter fun x => G.degree x<8
  let H := Lᶜ
  change ∃ A⊆H,A.card=8 ∧ (H\A).card=8 ∧ Independent G A ∧ Independent G (H\A)
  obtain ⟨six,_,⟨P,pl,ip,iq⟩,shape⟩ := Deficit85.paired_high_shape_85 G ht order mass cap types twins
  change (G.induce (L : Set V)).edgeFinset.card=9 at nine
  have fifty : (G.induce (H : Set V)).edgeFinset.card=52 := by
    rcases shape with ⟨five,_⟩|⟨_,yes⟩
    · change (G.induce (L : Set V)).edgeFinset.card=5 at five; omega
    · exact yes
  have vol : (∑ z∈H,(mask G H z).card)=104 := (FiveHighParts.induced_volume G H).trans (by rw [fifty])
  have small : (∑ z∈L,(mask G L z).card)=18 := (FiveHighParts.induced_volume G L).trans (by rw [nine])
  have ls : L.card=6 := six
  have hs : H.card=16 := by dsimp only [H]; rw [card_compl,order,ls]
  have full (x) (hx : x∈H) : G.degree x=8 := by
    have no : ¬G.degree x<8 := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_antisymm (cap x) (by omega)
  obtain ⟨pairs,parity⟩ := pair_data G L ls order types twins full
  let d (x : V) := (mask G H x).card
  have degree (x) (hx : x∈H) : d x=6 ∨ d x=8 := by
    have low := opposite_trace G ht L P pl ls ip iq small x
    have halves := mask_add G x L H disjoint_compl_right
    rw [show L∪H=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],full x hx] at halves
    obtain ⟨k,hk⟩ := parity x
    have ident : mask G H x=G.neighborFinset x\L := by ext; simp [mask,H]
    change (mask G H x).card=6 ∨ (mask G H x).card=8
    rw [←ident] at hk; omega
  let F := H.filter fun x => d x=8
  have fh : F⊆H := filter_subset _ _
  have cov : F∪(H\F)=H := union_sdiff_of_subset fh
  have dis : Disjoint F (H\F) := sdiff_disjoint.symm
  have count := sum_union (f:=d) dis
  change (∑ z∈H,d z)=104 at vol
  rw [cov,vol,sum_congr rfl (fun z (hz : z∈F) => (mem_filter.mp hz).2),
    sum_congr rfl (fun z (hz : z∈H\F) => (degree z (mem_sdiff.mp hz).1).resolve_right
      (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩))),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_sdiff_of_subset fh,hs] at count
  have four : F.card=4 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<F.card by omega)
  have two := pairs (G.neighborFinset x) (mem_image_of_mem _ (fh hx))
  obtain ⟨y,hy,ne⟩ : ∃ y∈F,G.neighborFinset y≠G.neighborFinset x := by
    by_contra! same
    have inc : F⊆H.filter fun y => G.neighborFinset y=G.neighborFinset x :=
      fun y hy => mem_filter.mpr ⟨fh hy,same y hy⟩
    have c := card_le_card inc
    change (H.filter fun y => G.neighborFinset y=G.neighborFinset x).card=2 at two
    rw [four,two] at c; omega
  have whole (w) (hw : w∈F) : mask G H w=G.neighborFinset w := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [G.card_neighborFinset_eq_degree,full w (fh hw)]
    exact (mem_filter.mp hw).2.ge
  let A := mask G H x
  let B := mask G H y
  have ax : A.card=8 := (mem_filter.mp hx).2
  have by8 : B.card=8 := (mem_filter.mp hy).2
  have ia : Independent G A := fun i hi j hj => neighbor_independent G ht x i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have ib : Independent G B := fun i hi j hj => neighbor_independent G ht y i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have diff : A≠B := fun h => ne ((whole y hy).symm.trans (h.symm.trans (whole x hx)))
  have sep := disjoint_eight_rows G H A B hs inter_subset_right inter_subset_right ax by8 ia ib diff
    (fun w hw => (degree w hw).elim (fun a => a.ge) (fun a => by change 6≤d w; omega)) vol
  have eq : B=H\A := eq_of_subset_of_card_le
    (fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun a => Finset.disjoint_left.mp sep a hz⟩)
    (by rw [card_sdiff_of_subset (show A⊆H from inter_subset_right),hs,ax,by8])
  exact ⟨A,inter_subset_right,ax,eq ▸ by8,ia,eq ▸ ib⟩

/-- In this case twelve undirected edge deletions suffice. -/
theorem paired_nine_cut_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (nine : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=9) :
    ∃ c : V → Bool,lossOn G univ c≤24 := by
  classical
  let L := univ.filter fun x => G.degree x<8
  obtain ⟨A,ah,_,_,ia,ir⟩ := paired_nine_bipartition_85 G ht order mass cap types twins nine
  obtain ⟨six,deg,⟨B,bl,ib,iq⟩,_⟩ := Deficit85.paired_high_shape_85 G ht order mass cap types twins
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
    rw [union_compl,show (mask G univ x).card=G.degree x by simp [mask],deg x hx] at m
    exact m.symm
  have h := sum_congr (s₁:=L) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show L.card=6 from six] at h
  have vol : (∑ z∈L,(mask G L z).card)=18 := (FiveHighParts.induced_volume G L).trans (by rw [nine])
  exact ⟨c,by omega⟩

/-- On the five-edge side, the two cubic vertices of the low induced graph
are adjacent and each remaining low vertex is a leaf. Every high vertex sees
zero, two or four low vertices. The counts at the two extremes are equal. -/
theorem paired_five_profile_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (five : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=5) :
    let L := univ.filter fun x => G.degree x<8
    let d := fun x => (G.neighborFinset x ∩ L).card
    (∃ a∈L,∃ b∈L,G.Adj a b ∧ d a=3 ∧ d b=3 ∧ ∀ x∈L,x≠a → x≠b → d x=1) ∧
      (∀ x∈Lᶜ,d x=0 ∨ d x=2 ∨ d x=4) ∧
      (Lᶜ.filter fun x => d x=0).card=(Lᶜ.filter fun x => d x=4).card := by
  classical
  let L := univ.filter fun x => G.degree x<8
  let H := Lᶜ
  let d (x : V) := (mask G L x).card
  change (∃ a∈L,∃ b∈L,G.Adj a b ∧ d a=3 ∧ d b=3 ∧ ∀ x∈L,x≠a → x≠b → d x=1) ∧
    (∀ x∈H,d x=0 ∨ d x=2 ∨ d x=4) ∧ (H.filter fun x => d x=0).card=(H.filter fun x => d x=4).card
  obtain ⟨six,low,_,_⟩ := Deficit85.paired_high_shape_85 G ht order mass cap types twins
  have ls : L.card=6 := six
  have hs : H.card=16 := by dsimp [H]; rw [card_compl,order,ls]
  have full (x) (hx : x∈H) : G.degree x=8 := by
    have no : ¬G.degree x<8 := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_antisymm (cap x) (by omega)
  obtain ⟨_,even⟩ := pair_data G L ls order types twins full
  have split (x) : d x+(mask G H x).card=G.degree x := by
    have t := mask_add G x L H disjoint_compl_right
    rw [show L∪H=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask]] at t
    exact t.symm
  have par (x) : 2 ∣ (mask G H x).card := by
    have ident : mask G H x=G.neighborFinset x\L := by ext; simp [mask,H]
    rw [ident]; exact even x
  have lc (x) (hx : x∈L) : d x=1 ∨ d x=3 := by
    have z := split x; rw [low x hx] at z
    obtain ⟨k,hk⟩ := par x
    have upper : d x≤6 := (card_le_card (show mask G L x⊆L from inter_subset_right)).trans_eq ls
    by_contra! no
    have fiveX : d x=5 := by omega
    have nx : x∉mask G L x := by simp [mask]
    have whole : mask G L x=L.erase x := eq_of_subset_of_card_le
      (fun y hy => mem_erase.mpr ⟨fun e => nx (e ▸ hy),(mem_inter.mp hy).2⟩)
      (by rw [card_erase_of_mem hx,ls]; exact fiveX.ge)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<(mask G H x).card by omega)
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have single : mask G L y={x} := by
      ext t
      constructor
      · intro h; apply mem_singleton.mpr; by_contra ne
        have inN : t∈mask G L x := whole.symm ▸ mem_erase.mpr ⟨ne,(mem_inter.mp h).2⟩
        exact neighbor_independent G ht x y t (mem_inter.mp hy).1 (mem_inter.mp inN).1
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
      · intro h; obtain rfl := mem_singleton.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,hx⟩
    have sy := split y
    rw [full y (mem_inter.mp hy).2] at sy
    have dy : d y=1 := congrArg card single |>.trans (card_singleton x)
    obtain ⟨j,hj⟩ := par y
    omega
  have vol : (∑ z∈L,d z)=10 := (FiveHighParts.induced_volume G L).trans (by rw [five])
  let C := L.filter fun x => d x=3
  have cl : C⊆L := filter_subset _ _
  have cov : C∪(L\C)=L := union_sdiff_of_subset cl
  have leaves (x) (hx : x∈L\C) : d x=1 := (lc x (mem_sdiff.mp hx).1).resolve_right
    (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  have count := sum_union (f:=d) (show Disjoint C (L\C) from sdiff_disjoint.symm)
  rw [cov,vol,sum_congr rfl (fun z (hz : z∈C) => (mem_filter.mp hz).2),sum_congr rfl leaves,
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_sdiff_of_subset cl,ls] at count
  have two : C.card=2 := by omega
  obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp two
  have ac : a∈C := ab ▸ mem_insert_self _ _
  have bc : b∈C := ab ▸ mem_insert_of_mem (mem_singleton_self _)
  have connected : G.Adj a b := by
    by_contra no
    have ind : Independent G C := by
      rw [ab]; intro x hx y hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      all_goals first | exact G.loopless.irrefl _ | exact no | exact fun e => no e.symm
    have z := independent_zero G C ind
    have inc := sum_congr (s₁:=C) rfl (fun x (_ : x∈C) => mask_add G x C (L\C) sdiff_disjoint.symm)
    rw [cov,sum_add_distrib,z,internal_sum G C (L\C)] at inc
    change (∑ x∈C,d x)=_ at inc
    rw [sum_congr rfl (fun x (hx : x∈C) => (mem_filter.mp hx).2),sum_const,Nat.nsmul_eq_mul,two] at inc
    have v := volume_union G C (L\C) sdiff_disjoint.symm
    rw [cov] at v
    change (∑ x∈L,d x)=_ at v
    rw [vol] at v; omega
  have high (x) (hx : x∈H) : d x=0 ∨ d x=2 ∨ d x=4 := by
    have z := split x; rw [full x hx] at z
    obtain ⟨k,hk⟩ := par x
    have sub : mask G L x⊆L := inter_subset_right
    have strict : mask G L x≠L := by
      intro e
      exact neighbor_independent G ht x a b (mem_inter.mp (e.symm ▸ cl ac : a∈mask G L x)).1
        (mem_inter.mp (e.symm ▸ cl bc : b∈mask G L x)).1 connected
    have bound := card_lt_card (ssubset_of_subset_of_ne sub strict)
    change d x<L.card at bound; omega
  refine ⟨⟨a,cl ac,b,cl bc,connected,(mem_filter.mp ac).2,(mem_filter.mp bc).2,?_⟩,high,?_⟩
  · intro x hx xa xb; apply leaves x (mem_sdiff.mpr ⟨hx,?_⟩)
    simp [ab,xa,xb]
  · have rows := sum_congr (s₁:=L) rfl (fun x hx => (split x).trans (low x hx))
    rw [sum_add_distrib,vol,sum_const,Nat.nsmul_eq_mul,ls] at rows
    have swap := internal_sum G L H
    change (∑ x∈L,(mask G H x).card)=(∑ x∈H,d x) at swap
    have balanced := sum_congr (s₁:=H) rfl (fun x hx => show
      d x + (if d x=0 then 2 else 0) = 2 + (if d x=4 then 2 else 0) by
      rcases high x hx with e|e|e <;> simp [e])
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,hs,sum_ite] at balanced
    omega

/-- Every high vertex sees exactly two low vertices when the latter span
five edges. In particular, collapsing the eight high pairs gives a cubic graph. -/
theorem paired_five_two_neighbors_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (five : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=5) :
    let L := univ.filter fun x => G.degree x<8
    ∀ x∈Lᶜ,(G.neighborFinset x∩L).card=2 := by
  classical
  let L := univ.filter fun x => G.degree x<8
  let H := Lᶜ
  let d (x : V) := (mask G L x).card
  change ∀ x∈H,d x=2
  obtain ⟨⟨a,al,b,bl,ab,da,db,_⟩,degrees,balance⟩ := paired_five_profile_85 G ht order mass cap types twins five
  obtain ⟨six,low,_,_⟩ := Deficit85.paired_high_shape_85 G ht order mass cap types twins
  let U := L\{a,b}
  let Z := H.filter fun x => d x=0
  let F := H.filter fun x => d x=4
  have counts : Z.card=F.card := balance
  have ls : L.card=6 := six
  have hs : H.card=16 := by dsimp [H]; rw [card_compl,order,ls]
  have us : U.card=4 := by
    dsimp [U]; rw [card_sdiff_of_subset (insert_subset al (singleton_subset_iff.mpr bl)),card_pair ab.ne,ls]
  have full (x) (hx : x∈H) : G.degree x=8 := by
    have no : ¬G.degree x<8 := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_antisymm (cap x) (by omega)
  have ⟨pairs,_⟩ := pair_data G L ls order types twins full
  have split (x) : d x+(mask G H x).card=G.degree x := by
    have t := mask_add G x L H disjoint_compl_right
    rw [show L∪H=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask]] at t
    exact t.symm
  have splitSet (x) : mask G L x∪mask G H x=G.neighborFinset x := by
    ext y; simp [mask,H]; tauto
  have avoids (x) (hx : x∈F) (v) (vl : v∈L) (dv : d v=3) : v∉mask G L x := by
    intro vx
    have dis : Disjoint (mask G L v) (mask G L x) := Finset.disjoint_left.mpr fun y yv yx =>
      neighbor_independent G ht x v y (mem_inter.mp vx).1 (mem_inter.mp yx).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp yv).1)
    have sub : mask G L v∪mask G L x⊆L := union_subset inter_subset_right inter_subset_right
    have n := card_le_card sub; rw [card_union_of_disjoint dis,ls] at n
    change d v+d x≤6 at n
    have dx := (mem_filter.mp hx).2; omega
  have fourLow (x) (hx : x∈F) : mask G L x=U := by
    apply eq_of_subset_of_card_le
    · intro v hv
      refine mem_sdiff.mpr ⟨(mem_inter.mp hv).2,?_⟩
      intro h; rcases mem_insert.mp h with e|e
      · exact avoids x hx a al da (e ▸ hv)
      · exact avoids x hx b bl db (mem_singleton.mp e ▸ hv)
    · rw [us]; exact (mem_filter.mp hx).2.ge
  have zeroNeighbor (x) (hx : x∈F) : mask G H x⊆Z := by
    intro y hy
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have inc : mask G L y⊆{a,b} := by
      intro t h; by_contra no
      have tU := mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩
      have tx : t∈mask G L x := (fourLow x hx).symm ▸ tU
      exact neighbor_independent G ht x y t (mem_inter.mp hy).1 (mem_inter.mp tx).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have neq : mask G L y≠{a,b} := by
      intro eq
      exact neighbor_independent G ht y a b (mem_inter.mp (eq.symm ▸ mem_insert_self a {b} : a∈mask G L y)).1
        (mem_inter.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self b) : b∈mask G L y)).1 ab
    have limit := card_lt_card (ssubset_of_subset_of_ne inc neq)
    rw [card_pair ab.ne] at limit
    change d y<2 at limit
    refine mem_filter.mpr ⟨(mem_inter.mp hy).2,?_⟩
    have dy : d y=0 ∨ d y=2 ∨ d y=4 := degrees y (mem_inter.mp hy).2
    omega
  let C := mask G H a ∪ mask G H b
  have center (x) (hx : x∈L) (dx : d x=3) : (mask G H x).card=4 := by
    have z := split x; rw [low x hx] at z; omega
  have sep : Disjoint (mask G H a) (mask G H b) := Finset.disjoint_left.mpr fun y ya yb =>
    neighbor_independent G ht a b y ((G.mem_neighborFinset _ _).mpr ab) (mem_inter.mp ya).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp yb).1)
  have cs : C.card=8 := by dsimp [C]; rw [card_union_of_disjoint sep,center a al da,center b bl db]
  have ch : C⊆H := union_subset inter_subset_right inter_subset_right
  have middle (x) (hx : x∈C) : d x=2 := by
    have xh := ch hx
    have touched (v) (vl : v∈L) (vx : x∈mask G H v) : v∈mask G L x := mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp vx).1).symm,vl⟩
    rcases mem_union.mp hx with xa|xb
    · have ax := touched a al xa
      have pos : 0<d x := card_pos.mpr ⟨_,ax⟩
      rcases degrees x xh with eq|ok|eq
      · change d x=0 at eq; omega
      · exact ok
      · exact False.elim (avoids x (mem_filter.mpr ⟨xh,eq⟩) a al da ax)
    · have bx := touched b bl xb
      have pos : 0<d x := card_pos.mpr ⟨_,bx⟩
      rcases degrees x xh with eq|ok|eq
      · change d x=0 at eq; omega
      · exact ok
      · exact False.elim (avoids x (mem_filter.mpr ⟨xh,eq⟩) b bl db bx)
  have zf : Disjoint Z F := Finset.disjoint_left.mpr fun x zx fx => by
    have z := (mem_filter.mp zx).2; have f := (mem_filter.mp fx).2; omega
  have room : Z∪F⊆H\C := by
    intro x hx
    rcases mem_union.mp hx with z|f
    · have zero := (mem_filter.mp z).2
      exact mem_sdiff.mpr ⟨(mem_filter.mp z).1,fun c => by have h := middle x c; omega⟩
    · have four := (mem_filter.mp f).2
      exact mem_sdiff.mpr ⟨(mem_filter.mp f).1,fun c => by have h := middle x c; omega⟩
  have space := card_le_card room
  rw [card_union_of_disjoint zf,card_sdiff_of_subset ch,hs,cs] at space
  have small : Z.card≤4 := by omega
  have same (x) (hx : x∈F) : G.neighborFinset x=U∪Z := by
    have high := split x; rw [full x (mem_filter.mp hx).1] at high
    have dx := (mem_filter.mp hx).2
    have eq := eq_of_subset_of_card_le (zeroNeighbor x hx) (show Z.card≤(mask G H x).card by omega)
    rw [←splitSet x,fourLow x hx,eq]
  have empty : F=∅ := by
    by_contra no
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr no
    have dx := (mem_filter.mp hx).2
    have sh := split x; rw [full x (mem_filter.mp hx).1] at sh
    have z := card_le_card (zeroNeighbor x hx)
    have two := pairs (G.neighborFinset x) (mem_image_of_mem _ (mem_filter.mp hx).1)
    change (H.filter fun y => G.neighborFinset y=G.neighborFinset x).card=2 at two
    have sub : F⊆H.filter fun y => G.neighborFinset y=G.neighborFinset x :=
      fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(same y hy).trans (same x hx).symm⟩
    have f := card_le_card sub; rw [two] at f; omega
  have ez : Z=∅ := card_eq_zero.mp (counts.trans (empty ▸ card_empty))
  intro x hx
  rcases degrees x hx with z|ok|f
  · exact False.elim (notMem_empty x (ez ▸ (mem_filter.mpr ⟨hx,z⟩ : x∈Z)))
  · exact ok
  · exact False.elim (notMem_empty x (empty ▸ (mem_filter.mpr ⟨hx,f⟩ : x∈F)))

private def lowRow : Fin 6 → Finset (Fin 6) :=
  ![{1,2,3}, {0,4,5}, {0}, {0}, {1}, {1}]

private def traceRow : Fin 10 → Finset (Fin 6) :=
  ![{1,2}, {1,3}, {0,4}, {0,5}, {2,4}, {2,5}, {3,4}, {3,5}, {2,3}, {4,5}]

private theorem label_low (ht : G.CliqueFree 3) (L : Finset V) (six : L.card=6)
    (shape : ∃ a∈L, ∃ b∈L,G.Adj a b ∧ (mask G L a).card=3 ∧ (mask G L b).card=3 ∧
      ∀ x∈L,x≠a → x≠b → (mask G L x).card=1) :
    ∃ v : Fin 6 → V,Function.Injective v ∧ univ.image v=L ∧
      ∀ i,mask G L (v i)=(lowRow i).image v := by
  classical
  obtain ⟨a,al,b,bl,ab,da,db,leaves⟩ := shape
  have ba : b∈mask G L a := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,bl⟩
  have aa : a∈mask G L b := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,al⟩
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp (show ((mask G L a).erase b).card=2 by rw [card_erase_of_mem ba,da])
  obtain ⟨r,s,rs,es⟩ := card_eq_two.mp (show ((mask G L b).erase a).card=2 by rw [card_erase_of_mem aa,db])
  have A : mask G L a={b,p,q} := by rw [←eq,insert_erase ba]
  have B : mask G L b={a,r,s} := by rw [←es,insert_erase aa]
  have dis : Disjoint (mask G L a) (mask G L b) := Finset.disjoint_left.mpr fun x xa xb =>
    neighbor_independent G ht a b x (mem_inter.mp ba).1 (mem_inter.mp xa).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp xb).1)
  have cov : mask G L a∪mask G L b=L := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    (by rw [card_union_of_disjoint dis,da,db,six])
  let v : Fin 6 → V := ![a,b,p,q,r,s]
  have verts : (univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide
  have cover : univ.image v=L := by
    rw [verts,←cov,A,B]
    ext z; simp [v]; tauto
  have inj : Function.Injective v := by
    have cardEq : (univ.image v).card=(univ : Finset (Fin 6)).card := by
      rw [cover,six,card_univ,Fintype.card_fin]
    intro i j e
    exact (card_image_iff.mp cardEq) (mem_univ i) (mem_univ j) e
  have val (i : Fin 6) : v i∈L := cover ▸ mem_image_of_mem _ (mem_univ i)
  have single (i j : Fin 6) (h0 : i≠0) (h1 : i≠1) (edge : v i∈mask G L (v j)) :
      mask G L (v i)={v j} := by
    have sz := leaves (v i) (val i) (fun e => h0 (inj (show v i=v 0 from e)))
      (fun e => h1 (inj (show v i=v 1 from e)))
    apply Eq.symm; apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp edge).1).symm,val j⟩)
    · rw [sz,card_singleton]
  refine ⟨v,inj,cover,?_⟩
  intro i; fin_cases i
  · simpa [lowRow,v] using A
  · simpa [lowRow,v] using B
  · simpa [lowRow] using single 2 0 (by decide) (by decide) (by change p∈mask G L a; rw [A]; simp)
  · simpa [lowRow] using single 3 0 (by decide) (by decide) (by change q∈mask G L a; rw [A]; simp)
  · simpa [lowRow] using single 4 1 (by decide) (by decide) (by change r∈mask G L b; rw [B]; simp)
  · simpa [lowRow] using single 5 1 (by decide) (by decide) (by change s∈mask G L b; rw [B]; simp)

private def containing (i : Fin 6) := univ.filter fun k => i∈traceRow k
private def allowed (k : Fin 10) := univ.filter fun j => Disjoint (traceRow k) (traceRow j)

private theorem all_traces (s : Finset (Fin 6)) (two : s.card=2)
    (ind : ∀ i∈s,∀ j∈s,j∉lowRow i) : ∃ k,traceRow k=s := by
  revert s
  decide +revert

private theorem trace_inj : Function.Injective traceRow := by
  intro i j; revert i j; decide

omit [Fintype V] in
private theorem fiber_card (H : Finset V) (kind : V → Fin 10) (I : Finset (Fin 10)) :
    (H.filter fun x => kind x∈I).card=∑ i∈I,(H.filter fun x => kind x=i).card := by
  classical
  let W := H.filter fun x => kind x∈I
  have eq := sum_fiberwise_of_maps_to (s:=W) (t:=I) (g:=kind)
    (fun x hx => (mem_filter.mp hx).2) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at eq
  refine eq.symm.trans (sum_congr rfl ?_)
  intro i hi
  congr 1; ext x
  simp only [W,mem_filter]; constructor
  · tauto
  · rintro ⟨h,e⟩; exact ⟨⟨h,e ▸ hi⟩,e⟩

omit [Fintype V] in
private theorem cross_witness (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {a b : V} (ne : a≠b) (no : ¬G.Adj a b) : ∃ x,G.Adj a x ∧ G.Adj b x := by
  classical
  obtain ⟨C,ia,ib,ca,cb⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : C.card=1 := by have t := ca.2; rw [card_insert_of_notMem ia] at t; omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  exact ⟨x,ca.1 (by simp) (by simp) (by simpa using ia),cb.1 (by simp) (by simp) (by simpa using ib)⟩

private theorem trace_counts (n : Fin 10 → ℕ) (tot : (∑ i,n i)=16)
    (col : ∀ j, (∑ i∈containing j,n i)=if j.val<2 then 4 else 6)
    (cross : ∀ i : Fin 10,4 ≤ i.val → i.val<8 → 2≤n i) :
    ∀ i : Fin 10,n i=if i.val<8 then 2 else 0 := by
  have all : (univ : Finset (Fin 10))={0,1,2,3,4,5,6,7,8,9} := by decide
  have eq0 := col 0; have eq1 := col 1; have eq2 := col 2
  have eq3 := col 3; have eq4 := col 4; have eq5 := col 5
  rw [show containing 0={2,3} by decide] at eq0
  rw [show containing 1={0,1} by decide] at eq1
  rw [show containing 2={0,4,5,8} by decide] at eq2
  rw [show containing 3={1,6,7,8} by decide] at eq3
  rw [show containing 4={2,4,6,9} by decide] at eq4
  rw [show containing 5={3,5,7,9} by decide] at eq5
  rw [all] at tot
  simp (disch := decide) only [sum_insert,sum_singleton] at eq0 eq1 eq2 eq3 eq4 eq5 tot
  norm_num at eq0 eq1 eq2 eq3 eq4 eq5 tot
  have h4 := cross 4 (by decide) (by decide); have h5 := cross 5 (by decide) (by decide)
  have h6 := cross 6 (by decide) (by decide); have h7 := cross 7 (by decide) (by decide)
  intro i; fin_cases i
  · change n 0=2; omega
  · change n 1=2; omega
  · change n 2=2; omega
  · change n 3=2; omega
  · change n 4=2; omega
  · change n 5=2; omega
  · change n 6=2; omega
  · change n 7=2; omega
  · change n 8=0; omega
  · change n 9=0; omega

private theorem canonical_contradiction (ht : G.CliqueFree 3) (H : Finset V) (k : V → Fin 10)
    (size : ∀ i : Fin 10,(H.filter fun x => k x=i).card=if i.val<8 then 2 else 0)
    (deg : ∀ x∈H,(mask G H x).card=6)
    (compat : ∀ x∈H,∀ y∈H,G.Adj x y → k y∈allowed (k x)) : False := by
  classical
  let region (I : Finset (Fin 10)) := H.filter fun x => k x∈I
  have vol (I) : (region I).card=∑ i∈I,(if i.val<8 then 2 else 0) :=
    (fiber_card H k I).trans (sum_congr rfl fun i _ => size i)
  have sub (x) (hx : x∈H) : mask G H x⊆region (allowed (k x)) := fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2,compat x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
  have forced (x) (hx : x∈H) (lo : 4≤(k x).val) (hi : (k x).val<8) :
      mask G H x=region (allowed (k x)) := by
    apply eq_of_subset_of_card_le (sub x hx)
    rw [vol,deg x hx]
    exact (show ∀ i : Fin 10,4 ≤ i.val → i.val<8 → (∑ j∈allowed i,(if j.val<8 then 2 else 0 : ℕ))≤6 by decide) (k x) lo hi
  have get (i : Fin 10) (hi : i.val<8) : ∃ x∈H,k x=i := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(H.filter fun x => k x=i).card by rw [size,if_pos hi]; decide)
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  obtain ⟨x,hx,kx⟩ := get 0 (by decide)
  obtain ⟨y,hy,ky⟩ : ∃ y∈mask G H x,k y=2 ∨ k y=3 := by
    by_contra! no
    let I := (allowed 0)\{2,3}
    have inc : mask G H x⊆region I := by
      intro y hy
      obtain ⟨yh,mem⟩ := mem_filter.mp (sub x hx hy)
      rw [kx] at mem
      exact mem_filter.mpr ⟨yh,mem_sdiff.mpr ⟨mem,by simpa using no y hy⟩⟩
    have limit := card_le_card inc; rw [vol,deg x hx] at limit
    have total : (∑ j∈I,(if j.val<8 then 2 else 0 : ℕ))=4 := by decide
    omega
  obtain ⟨z,hz,kz,tx,ty⟩ : ∃ z∈H,(k z=6 ∨ k z=7) ∧ k x∈allowed (k z) ∧ k y∈allowed (k z) := by
    rcases ky with eq|eq
    · obtain ⟨z,hz,h⟩ := get 7 (by decide)
      refine ⟨z,hz,.inr h,?_,?_⟩ <;> rw [h] <;> first | rw [kx]; decide | rw [eq]; decide
    · obtain ⟨z,hz,h⟩ := get 6 (by decide)
      refine ⟨z,hz,.inl h,?_,?_⟩ <;> rw [h] <;> first | rw [kx]; decide | rw [eq]; decide
  have eq := forced z hz (by rcases kz with h|h <;> rw [h] <;> decide) (by rcases kz with h|h <;> rw [h] <;> decide)
  have zx : x∈mask G H z := eq.symm ▸ mem_filter.mpr ⟨hx,tx⟩
  have zy : y∈mask G H z := eq.symm ▸ mem_filter.mpr ⟨(mem_inter.mp hy).2,ty⟩
  exact neighbor_independent G ht z x y (mem_inter.mp zx).1 (mem_inter.mp zy).1
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)

/-- In a maximal triangle-free graph of the paired type, the five-edge
alternative is impossible. Each pair of opposite leaves needs a common
neighbour; the resulting eight high classes would force a triangle. -/
theorem paired_five_impossible_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x)
    (five : (G.induce ((univ.filter fun x => G.degree x<8) : Set V)).edgeFinset.card=5) :
    False := by
  classical
  let L := univ.filter fun x => G.degree x<8
  let H := Lᶜ
  obtain ⟨six,low,_,_⟩ := Deficit85.paired_high_shape_85 G sat.prop order mass cap types twins
  obtain ⟨shape,_,_⟩ := paired_five_profile_85 G sat.prop order mass cap types twins five
  have two := paired_five_two_neighbors_85 G sat.prop order mass cap types twins five
  change ∀ x∈H,(mask G L x).card=2 at two
  have ls : L.card=6 := six
  have hs : H.card=16 := by dsimp [H]; rw [card_compl,order,ls]
  obtain ⟨v,inj,cover,rows⟩ := label_low G sat.prop L ls shape
  have vl (i) : v i∈L := cover ▸ mem_image_of_mem _ (mem_univ i)
  have rowAdj (i j) : G.Adj (v i) (v j) ↔ j∈lowRow i := by
    have eq : v j∈mask G L (v i) ↔ G.Adj (v i) (v j) := by simp [mask,vl]
    rw [←eq,rows]
    exact ⟨fun h => by obtain ⟨t,ht,e⟩ := mem_image.mp h; exact inj e ▸ ht, mem_image_of_mem _⟩
  have full (x) (hx : x∈H) : G.degree x=8 := by
    have no : ¬G.degree x<8 := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_antisymm (cap x) (by omega)
  have split (x) : (mask G L x).card+(mask G H x).card=G.degree x := by
    have t := mask_add G x L H disjoint_compl_right
    rw [show L∪H=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask]] at t
    exact t.symm
  have dh (x) (hx : x∈H) : (mask G H x).card=6 := by
    have s := split x; rw [two x hx,full x hx] at s; omega
  let trace (x : V) := univ.filter fun i => G.Adj x (v i)
  have img (x) : (trace x).image v=mask G L x := by
    ext y
    constructor
    · rintro hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2,vl i⟩
    · intro hy
      obtain ⟨j,_,eq⟩ := mem_image.mp (cover.symm ▸ (mem_inter.mp hy).2 : y∈univ.image v)
      subst y
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1⟩,rfl⟩
  have traced (x) (hx : x∈H) : ∃ k,traceRow k=trace x := by
    apply all_traces
    · rw [←card_image_of_injective _ inj,img,two x hx]
    · intro i hi j hj; exact fun edge => neighbor_independent G sat.prop x (v i) (v j)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2)
        ((rowAdj i j).mpr edge)
  let k (x : V) : Fin 10 := if hx : x∈H then (traced x hx).choose else 0
  have tk (x) (hx : x∈H) : traceRow (k x)=trace x := by
    dsimp only [k]; rw [dif_pos hx]; exact (traced x hx).choose_spec
  let n (i : Fin 10) := (H.filter fun x => k x=i).card
  have all := fiber_card H k univ
  have total : (∑ j,n j)=16 := by simpa [n,hs] using all.symm
  have col (i : Fin 6) : (∑ j∈containing i,n j)=if i.val<2 then 4 else 6 := by
    have eq : (H.filter fun x => k x∈containing i)=mask G H (v i) := by
      ext x; constructor
      · intro h; obtain ⟨xh,hi⟩ := mem_filter.mp h
        have m : i∈trace x := tk x xh ▸ (mem_filter.mp hi).2
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp m).2.symm,xh⟩
      · intro h; obtain ⟨vi,xh⟩ := mem_inter.mp h
        refine mem_filter.mpr ⟨xh,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        rw [tk x xh]; exact mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset _ _).mp vi).symm⟩
    change (∑ j∈containing i,(H.filter fun x => k x=j).card)=_
    rw [←fiber_card,eq]
    have bal := split (v i)
    rw [low (v i) (vl i),rows,card_image_of_injective _ inj] at bal
    have sz := (show ∀ j : Fin 6,(lowRow j).card=if j.val<2 then 3 else 1 by decide) i
    split <;> split at sz <;> omega
  have cross (i : Fin 10) (lo : 4 ≤ i.val) (hi : i.val<8) : 2≤n i := by
    have spec : ∀ j : Fin 10,4 ≤ j.val → j.val<8 → ∃ p q : Fin 6,
        p≠q ∧ q∉lowRow p ∧ Disjoint (lowRow p) (lowRow q) ∧ traceRow j={p,q} := by decide
    obtain ⟨p,q,pq,non,apart,row⟩ := spec i lo hi
    obtain ⟨x,ax,bx⟩ := cross_witness G sat (inj.ne pq) (fun e => non ((rowAdj p q).mp e))
    have xh : x∈H := by
      apply mem_compl.mpr; intro xl
      obtain ⟨r,_,rfl⟩ := mem_image.mp (cover.symm ▸ xl : x∈univ.image v)
      exact Finset.disjoint_left.mp apart ((rowAdj p r).mp ax) ((rowAdj q r).mp bx)
    have witness (y) (yh : y∈H) (a : G.Adj (v p) y) (b : G.Adj (v q) y) : k y=i := by
      apply trace_inj; rw [tk y yh,row]
      apply Eq.symm; apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mpr ⟨mem_univ _,a.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,b.symm⟩))
      · rw [←card_image_of_injective (trace y) inj,img,two y yh,card_pair pq]
    obtain ⟨y,ne,tw⟩ := twins x (full x xh)
    have dy := congrArg card tw
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full x xh] at dy
    have yh : y∈H := mem_compl.mpr (fun h => by have u := (mem_filter.mp h).2; omega)
    have same (w) (adj : G.Adj w x) : G.Adj w y := ((G.mem_neighborFinset _ _).mp
      (tw.symm ▸ (G.mem_neighborFinset _ _).mpr adj.symm : w∈G.neighborFinset y)).symm
    have inc : ({y,x} : Finset V)⊆H.filter fun z => k z=i := insert_subset
      (mem_filter.mpr ⟨yh,witness y yh (same _ ax) (same _ bx)⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨xh,witness x xh ax bx⟩))
    simpa only [card_pair ne] using card_le_card inc
  apply canonical_contradiction G sat.prop H k (trace_counts n total col cross) dh
  intro x xh y yh xy
  apply mem_filter.mpr; refine ⟨mem_univ _,Finset.disjoint_left.mpr ?_⟩
  intro i ix iy
  rw [tk x xh] at ix; rw [tk y yh] at iy
  exact neighbor_independent G sat.prop (v i) x y
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp ix).2.symm)
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp iy).2.symm) xy

/-- The entire paired-degree-eight case admits a cut after at most twelve
undirected edge deletions. -/
theorem paired_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (twins : ∀ x,G.degree x=8 → ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x) :
    ∃ c : V → Bool,lossOn G univ c≤24 := by
  obtain ⟨_,_,_,shape⟩ := Deficit85.paired_high_shape_85 G sat.prop order mass cap types twins
  rcases shape with ⟨five,_⟩|⟨nine,_⟩
  · exact (paired_five_impossible_85 G sat order mass cap types twins five).elim
  · exact paired_nine_cut_85 G sat.prop order mass cap types twins nine

/-- A remaining obstruction must have a degree-eight vertex with a unique
open neighbourhood. -/
theorem high_singleton_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ x,G.degree x=8 ∧ ∀ y,G.neighborFinset y=G.neighborFinset x → y=x := by
  classical
  by_contra! none
  have twins (x) (dx : G.degree x=8) : ∃ y,y≠x ∧ G.neighborFinset y=G.neighborFinset x := by
    obtain ⟨y,eq,ne⟩ := none x dx
    exact ⟨y,ne,eq⟩
  obtain ⟨c,h⟩ := paired_cut_85 G sat order mass cap types twins
  exact bad ⟨c,by omega⟩

/-- If all degrees are at least seven, a singleton high vertex in an
obstruction must have at least two degree-seven neighbours. -/
theorem singleton_seven_neighbors_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (floor : ∀ x,7≤G.degree x) (x : V) (dx : G.degree x=8)
    (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    2≤((G.neighborFinset x).filter fun y => G.degree y=7).card := by
  classical
  let T := (G.neighborFinset x).filter fun y => G.degree y=7
  change 2≤T.card
  have missed (y) (hy : y∈G.neighborFinset x) (nt : y∉T) : G.degree y=8 := by
    have no : G.degree y≠7 := fun e => nt (mem_filter.mpr ⟨hy,e⟩)
    have lo := floor y; have hi := cap y; omega
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  obtain ⟨l,hl⟩ : T.Nonempty := by
    by_contra no
    exact clean_repeats G sat.prop order cap alpha x dx (fun y hy => missed y hy (fun h => no ⟨_,h⟩))
      (mem_filter.mpr ⟨mem_univ _,unique⟩)
  by_contra! small
  have one : T.card=1 := by have h := card_pos.mpr (show T.Nonempty from ⟨l,hl⟩); omega
  have eq : T={l} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hl) (by rw [card_singleton,one])).symm
  have clean (j) (hj : j∈(G.neighborFinset x).erase l) : G.degree j=8 :=
    missed j (mem_erase.mp hj).2 (fun t => (mem_erase.mp hj).1 (mem_singleton.mp (eq ▸ t)))
  obtain ⟨z,_,_,lim,_⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap dx (mem_filter.mp hl).1 clean unique bad
  have lo := floor l; have hi := floor z; omega

#print axioms paired_nine_bipartition_85
#print axioms paired_nine_cut_85
#print axioms paired_five_profile_85
#print axioms paired_five_two_neighbors_85
#print axioms paired_five_impossible_85
#print axioms paired_cut_85
#print axioms high_singleton_85
#print axioms singleton_seven_neighbors_85
end Erdos23AdjacentNine.Paired85
