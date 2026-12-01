import AdjacentNine

/-! Four residual edges at adjacent degree-seven vertices in the 86-edge case of Erdős 23. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private residual_edge_frame mask mask_add mask_disjoint Independent volume_peel independent_zero internal_sum general_cut shift_into loss_compl_side neighbor_independent from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem one_deficit_rows (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let R : Finset V := {u,v}
    let C := (G.neighborFinset u∪G.neighborFinset v)\R
    (G.induce (F : Set V)).edgeFinset.card=4 → (∑ i∈F,(8-G.degree i))=1 →
    F.card=8 ∧ C.card=12 ∧ (∑ i∈C,(8-G.degree i))=1 ∧
      (∀ i∈C,1+(mask G C i).card+(mask G F i).card=G.degree i) ∧
      (∑ i∈C,(mask G C i).card)=28 ∧ (lossOn G univ (fun x => decide (x∈C)))=38 := by
  classical
  intro F R C size df
  let W := G.neighborFinset u∪G.neighborFinset v
  let D (i : V) := 8-G.degree i
  change (∑ i∈F,D i)=1 at df
  have fc := (adjacent_sevens_window_86 G ht order mass cap uv du dv bad).1
  have wr : R⊆W := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have rc : R.card=2 := card_pair uv.ne
  have wrsplit : R∪C=W := union_sdiff_of_subset wr
  have sep : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have wc : W.card=14 := by change Wᶜ.card=8 at fc; rw [card_compl,order] at fc; have := card_le_univ W; omega
  have cc : C.card=12 := by change (W\R).card=12; rw [card_sdiff_of_subset wr,wc,rc]
  have digits (S : Finset V) : (∑ i∈S,D i)+(∑ i∈S,G.degree i)=S.card*8 := by
    have h := sum_congr (s₁:=S) rfl (fun i _ => show D i+G.degree i=8 from Nat.sub_add_cancel (cap i))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using h
  have allv := digits univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at allv
  have dc := sum_add_sum_compl W D
  change (∑ i∈W,D i)+(∑ i∈F,D i)=_ at dc
  rw [df,←wrsplit,sum_union sep,show (∑ i∈R,D i)=2 by
    change (∑ i∈({u,v} : Finset V),D i)=2; rw [sum_pair uv.ne]; simp [D,du,dv]] at dc
  have cd : (∑ i∈C,D i)=1 := by omega
  have ab : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by simpa [mask] using mask_disjoint G ht univ uv
  have one (i) (im : i∈C) : (mask G R i).card=1 := by
    rcases mem_union.mp (mem_sdiff.mp im).1 with a|b
    · have e := ((G.mem_neighborFinset _ _).mp a).symm
      have n : ¬G.Adj i v := fun h => disjoint_left.mp ab a ((G.mem_neighborFinset _ _).mpr h.symm)
      have eq : mask G R i={u} := by ext; simp [mask,R,e,n]
      simp [eq]
    · have e := ((G.mem_neighborFinset _ _).mp b).symm
      have n : ¬G.Adj i u := fun h => disjoint_left.mp ab ((G.mem_neighborFinset _ _).mpr h.symm) b
      have eq : mask G R i={v} := by ext; simp [mask,R,e,n]
      simp [eq]
  have row (i) : (mask G R i).card+(mask G C i).card+(mask G F i).card=G.degree i := by
    rw [←mask_add G i R C sep,wrsplit,←mask_add G i W F (show Disjoint W F from disjoint_compl_right),
      show W∪F=univ from union_compl W]; simp [mask]
  have no (f) (fm : f∈F) : (mask G R f).card=0 := by
    have hu : ¬G.Adj f u := fun h => mem_compl.mp fm (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.symm))
    have hv : ¬G.Adj f v := fun h => mem_compl.mp fm (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))
    have eq : mask G R f=∅ := by ext; simp [R,mask,hu,hv]
    simp [eq]
  have fr (f) (fm : f∈F) : (mask G C f).card+(mask G F f).card=G.degree f := by have h := row f; rwa [no f fm,zero_add] at h
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*_ at vol
  rw [size] at vol
  have sum := sum_congr (s₁:=F) rfl fr
  rw [sum_add_distrib,vol] at sum
  have fg := digits F
  rw [df,fc] at fg
  have inc : (∑ i∈F,(mask G C i).card)=55 := by omega
  have cr (i) (im : i∈C) : 1+(mask G C i).card+(mask G F i).card=G.degree i := by
    have h := row i; rwa [one i im] at h
  have cg := digits C
  rw [cd,cc] at cg
  have total := sum_congr (s₁:=C) rfl cr
  rw [sum_add_distrib,sum_add_distrib,internal_sum G C F,inc,sum_const,cc,Nat.nsmul_eq_mul] at total
  have volC : (∑ i∈C,(mask G C i).card)=28 := by omega
  refine ⟨fc,cc,cd,cr,volC,?_⟩
  have cross := sum_congr (s₁:=C) rfl (fun x _ => card_sdiff_add_card_inter (G.neighborFinset x) C)
  change (∑ x∈C,((G.neighborFinset x\C).card+(mask G C x).card))=_ at cross
  rw [sum_add_distrib,volC,sum_congr (s₁:=C) rfl (fun x _ => G.card_neighborFinset_eq_degree x)] at cross
  have cost := general_cut G C; rw [mass] at cost; omega

-- An abstract count for the two independent sides of the central graph.
private theorem fourteen_forces_zero (A B C : Finset V) (q : V) (qA : q∈A)
    (cover : A∪B=C) (sep : Disjoint A B) (ac : A.card=6) (bc : B.card=6)
    (ia : Independent G A) (ib : Independent G B)
    (va : (∑ x∈A,(mask G C x).card)=14) (vb : (∑ x∈B,(mask G C x).card)=14)
    (mx : ∀ x∈C,(mask G C x).card≤4)
    (edge : ∀ x∈A,∀ y∈B,G.Adj x y →
      6≤(mask G C x).card+(mask G C y).card+(if x=q then 1 else 0)) :
    ∃ x∈C,x≠q ∧ (mask G C x).card=0 := by
  classical
  by_contra! nonzero
  let d (x : V) := (mask G C x).card
  change (∑ x∈A,d x)=14 at va
  change (∑ x∈B,d x)=14 at vb
  have as' : A⊆C := cover ▸ subset_union_left
  have bs' : B⊆C := cover ▸ subset_union_right
  have opp (K L : Finset V) (e : K∪L=C) (ind : Independent G K) {x} (xm : x∈K) : mask G C x⊆L :=
    fun y ym => (mem_union.mp (e.symm ▸ (mem_inter.mp ym).2)).resolve_left
      (fun yk => ind x xm y yk ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  let T := A.erase q
  have tc : T.card=5 := by change (A.erase q).card=5; rw [card_erase_of_mem qA,ac]
  have vv := add_sum_erase A d qA
  change d q+(∑ x∈T,d x)=_ at vv
  have reg (x) (xt : x∈T) : 2≤d x := by
    obtain ⟨ne,xa⟩ := mem_erase.mp xt
    have n := nonzero x (as' xa) ne
    obtain ⟨y,ym⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
    have yb := opp A B cover ia xa ym
    have h := edge x xa y yb ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    rw [if_neg ne] at h; have := mx y (bs' yb)
    change 2≤(mask G C x).card; omega
  -- Each ordinary two-valent vertex on A needs two four-valent neighbors on B.
  let H := B.filter (fun y => d y=4)
  have high (x) (xt : x∈T) (dx : d x=2) : mask G C x⊆H := by
    obtain ⟨ne,xa⟩ := mem_erase.mp xt
    intro y ym
    have yb := opp A B cover ia xa ym
    have h := edge x xa y yb ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    rw [if_neg ne] at h
    have yc := mx y (bs' yb)
    change (mask G C x).card=2 at dx
    exact mem_filter.mpr ⟨yb,show (mask G C y).card=4 by omega⟩
  have two : ∃ x∈T,d x=2 := by
    by_contra! none
    have h := sum_le_sum (s:=T) (fun x xm => show 3≤d x by have := reg x xm; have := none x xm; omega)
    rw [sum_const,tc,Nat.nsmul_eq_mul] at h; omega
  obtain ⟨x,xt,dx⟩ := two
  have atLeast : 2≤H.card := dx ▸ card_le_card (high x xt dx)
  have hs : H⊆B := filter_subset ..
  have tally (k : ℕ) (floor : ∀ y∈B,k≤d y) : 4*H.card+k*(6-H.card)≤14 := by
    have first := sum_congr (s₁:=H) rfl (fun y ym => (mem_filter.mp ym).2 : ∀ y∈H,d y=4)
    have rest := sum_le_sum (s:=B\H) (fun y ym => floor y (mem_sdiff.mp ym).1)
    have total := sum_sdiff hs (f:=d)
    rw [first,sum_const,Nat.nsmul_eq_mul,vb] at total
    rw [sum_const,card_sdiff_of_subset hs,bc,Nat.nsmul_eq_mul] at rest
    simpa only [Nat.mul_comm] using (show H.card*4+(6-H.card)*k≤14 by omega)
  -- The 14 incidences on B allow at most two four-valent vertices. Having
  -- two forces a one-valent vertex, whose only possible neighbor is q of degree four.
  have posB (y) (yb : y∈B) : 1≤d y := Nat.pos_of_ne_zero (nonzero y (bs' yb) (fun eq => disjoint_left.mp sep qA (eq ▸ yb)))
  have bnd := tally 1 posB
  have limit := card_le_card hs
  have hcap : H.card≤2 := by omega
  obtain ⟨b,bm,db⟩ : ∃ b∈B,d b=1 := by
    by_contra! none
    have k := tally 2 (fun y ym => by have := posB y ym; have := none y ym; omega)
    omega
  obtain ⟨a,am⟩ := card_pos.mp (show 0<(mask G C b).card by change 0<d b; omega)
  have ab := (G.mem_neighborFinset _ _).mp (mem_inter.mp am).1
  have aa := opp B A ((union_comm ..).trans cover) ib bm am
  have k := edge a aa b bm ab.symm
  have m := mx a (as' aa)
  change 6≤d a+d b+_ at k
  change d a≤4 at m
  have eq : a=q := by by_contra ne; rw [if_neg ne] at k; omega
  subst a
  rw [if_pos rfl] at k
  have dq : d q=4 := by omega
  -- All five remaining vertices of A are two-valent. Their ten incidences
  -- exceed the combined capacity of the two four-valent vertices on B.
  have sumT : (∑ x∈T,d x)=10 := by omega
  have flat (x) (xm : x∈T) : d x=2 := by
    have eqsum : (∑ _x∈T,2)=(∑ x∈T,d x) := by rw [sum_const,tc,Nat.nsmul_eq_mul,sumT]
    exact ((sum_eq_sum_iff_of_le reg).mp eqsum x xm).symm
  have same (x) (xm : x∈T) : mask G H x=mask G C x := Subset.antisymm
    (inter_subset_inter (Subset.rfl) (hs.trans bs'))
    (fun y ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,high x xm (flat x xm) ym⟩)
  have vol := internal_sum G T H
  rw [sum_congr (s₁:=T) rfl (fun x xm => congrArg card (same x xm))] at vol
  change (∑ x∈T,d x)=_ at vol
  have top := sum_le_sum (s:=H) (fun y ym => show (mask G T y).card≤4 from
    (card_le_card (inter_subset_inter (Subset.rfl) (show T⊆C from (erase_subset ..).trans as'))).trans (mx y (bs' (hs ym))))
  rw [sum_const,Nat.nsmul_eq_mul] at top; omega

/-- At deficit one, failure of the cut forces a full-degree central vertex
whose seven non-root neighbors lie in the residual set. The missed residual
vertex meets every residual edge. -/
theorem adjacent_sevens_four_common_center_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=4 → (∑ i∈F,(8-G.degree i))=1 →
    ∃ s∈F,∃ x∈C,G.degree x=8 ∧ G.neighborFinset x∩C=∅ ∧
      G.neighborFinset x∩F=F.erase s ∧ ∀ a∈F,∀ b∈F,G.Adj a b → a=s ∨ b=s := by
  classical
  intro F C size df
  obtain ⟨fc,_,cd,row,total,cost⟩ := one_deficit_rows G ht order mass cap uv du dv bad size df
  change F.card=8 at fc
  change (∑ x∈C,(8-G.degree x))=1 at cd
  change ∀ x∈C,1+(mask G C x).card+(mask G F x).card=G.degree x at row
  change (∑ x∈C,(mask G C x).card)=28 at total
  change lossOn G univ (fun x => decide (x∈C))=38 at cost
  obtain ⟨q,qc,low⟩ : ∃ q∈C,G.degree q<8 := by
    by_contra! all
    have zero := sum_eq_zero (s:=C) (f:=fun z => 8-G.degree z) (fun z zm => Nat.sub_eq_zero_of_le (all z zm))
    omega
  have dq : G.degree q=7 := by
    have h := single_le_sum (s:=C) (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) qc
    rw [cd] at h; omega
  have regular (x) (xc : x∈C) (ne : x≠q) : G.degree x=8 := by
    have h := sum_le_sum_of_subset (f:=fun z => 8-G.degree z) (insert_subset xc (singleton_subset_iff.mpr qc))
    rw [sum_pair ne,cd,dq] at h; have := cap x; omega
  -- The starting cut loses 19 edges. Moving a vertex with at least five
  -- central neighbors would gain the two crossing edges still needed.
  have mx (x) (xc : x∈C) : (mask G C x).card≤4 := by
    let S := Cᶜ
    have sep : Disjoint S {x} := disjoint_singleton_right.mpr (fun m => mem_compl.mp m xc)
    have one : Independent G {x} := fun a am b bm => by rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
    have sw := shift_into G S {x} sep one
    rw [sum_singleton,sum_singleton,show lossOn G univ (fun z => decide (z∈S))=38 from (loss_compl_side G C).trans cost] at sw
    have far : 34<lossOn G univ (fun z => decide (z∈S∪{x})) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
    have part := mask_add G x C S (show Disjoint C S from disjoint_compl_right)
    rw [show C∪S=univ from union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],G.card_neighborFinset_eq_degree] at part
    have := cap x; omega
  let U := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have core : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [C,U,B]
    by_cases xv : x=v
    · subst x; simp [C,U,B]
    simp [C,U,B,xu,xv]
  have rev : B∪U=C := (union_comm ..).trans core
  have ub : Disjoint U B := (show Disjoint (G.neighborFinset u) (G.neighborFinset v) by simpa [mask] using mask_disjoint G ht univ uv).mono (erase_subset ..) (erase_subset ..)
  have uc : U.card=6 := by change ((G.neighborFinset u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have bc : B.card=6 := by change ((G.neighborFinset v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have oi (z t : V) : Independent G ((G.neighborFinset z).erase t) :=
    fun x xm y ym => neighbor_independent G ht z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  have sums := volume_peel G B U ub.symm
  rw [rev,independent_zero G B (oi v u),independent_zero G U (oi u v),total] at sums
  have vu : (∑ x∈U,(mask G C x).card)=14 := by omega
  have sumU := sum_union (f:=fun x => (mask G C x).card) ub
  rw [core,total,vu] at sumU
  have vb : (∑ x∈B,(mask G C x).card)=14 := by omega
  have edge (A T : Finset V) (cover : A∪T=C) (sep : Disjoint A T) (qa : q∈A)
      (x) (xa : x∈A) (y) (yt : y∈T) (xy : G.Adj x y) :
      6≤(mask G C x).card+(mask G C y).card+(if x=q then 1 else 0) := by
    have sc : A⊆C := cover ▸ subset_union_left
    have tc : T⊆C := cover ▸ subset_union_right
    have h := card_le_card (show mask G F x∪mask G F y⊆F from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G ht F xy),fc] at h
    have yr := row y (tc yt); rw [regular y (tc yt) (fun eq => disjoint_left.mp sep qa (eq ▸ yt))] at yr
    have xr := row x (sc xa)
    by_cases eq : x=q
    · subst x; rw [dq] at xr; rw [if_pos rfl]; omega
    · rw [regular x (sc xa) eq] at xr; rw [if_neg eq]; omega
  obtain ⟨x,xc,ne,zero⟩ : ∃ x∈C,x≠q ∧ (mask G C x).card=0 := by
    rcases mem_union.mp (core.symm ▸ qc) with qu|qb
    · exact fourteen_forces_zero G U B C q qu core ub uc bc (oi u v) (oi v u) vu vb mx (edge U B core ub qu)
    · exact fourteen_forces_zero G B U C q qb rev ub.symm bc uc (oi v u) (oi u v) vb vu mx (edge B U rev ub.symm qb)
  have full := regular x xc ne
  have xr := row x xc; rw [zero,full] at xr
  let K := mask G F x
  have ks : K⊆F := inter_subset_right
  have kc : K.card=7 := by change (mask G F x).card=7; omega
  have single : (F\K).card=1 := by rw [card_sdiff_of_subset ks,fc,kc]
  obtain ⟨s,only⟩ := card_eq_one.mp single
  have sm : s∈F\K := only.symm ▸ mem_singleton_self s
  have all (a) (af : a∈F) (ne : a≠s) : a∈K := by
    by_contra no; exact ne (mem_singleton.mp (only ▸ mem_sdiff.mpr ⟨af,no⟩))
  have eq : K=F.erase s := eq_of_subset_of_card_le (fun a am => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp sm).2 (e ▸ am),ks am⟩) (by rw [card_erase_of_mem (mem_sdiff.mp sm).1,fc,kc])
  refine ⟨s,(mem_sdiff.mp sm).1,x,xc,full,card_eq_zero.mp zero,eq,?_⟩
  intro a af b bf ab
  by_contra! no
  exact neighbor_independent G ht x a b (mem_inter.mp (all a af no.1)).1 (mem_inter.mp (all b bf no.2)).1 ab

#print axioms adjacent_sevens_four_common_center_86

/-- Two vertex-disjoint residual edges suffice for a cut deleting at most seventeen
edges, irrespective of where the degree deficit lies. Maximality is unnecessary here. -/
theorem adjacent_sevens_four_matching_cut_86 (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=4 →
    ∀ a∈F,∀ b∈F,∀ g∈F,∀ h∈F,G.Adj a b → G.Adj g h → Disjoint ({a,b}:Finset V) {g,h} →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size a af b bf g gf h hf ab gh apart
  by_contra bad
  let d := ∑ i∈F,(8-G.degree i)
  have budget : d≤2 := (adjacent_sevens_window_86 G ht order mass cap uv du dv bad).2.1
  have nz : d≠0 := by
    intro z
    apply bad (adjacent_sevens_four_full_cut_86 G ht order mass cap uv du dv size ?_)
    intro i im
    have h := single_le_sum (s:=F) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (show i∈F from im)
    change 8-G.degree i≤d at h; have := cap i; omega
  have nt : d≠2 := fun dd => bad (adjacent_sevens_four_deficit_two_matching_cut_86 G ht order mass cap uv du dv size dd a af b bf g gf h hf ab gh apart)
  have df : d=1 := by omega
  obtain ⟨s,_,_,_,_,_,_,hub⟩ := adjacent_sevens_four_common_center_86 G ht order mass cap uv du dv bad size df
  have p : s∈({a,b}:Finset V) := by rcases hub a af b bf ab with e|e <;> simp [←e]
  have r : s∈({g,h}:Finset V) := by rcases hub g gf h hf gh with e|e <;> simp [←e]
  exact disjoint_left.mp apart p r

#print axioms adjacent_sevens_four_matching_cut_86

/-- Four residual edges suffice for the seventeen-deletion cut in a maximal graph. -/
theorem adjacent_sevens_four_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=4 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size
  by_contra bad
  have ht := sat.prop
  have df : (∑ i∈F,(8-G.degree i))=1 := adjacent_sevens_four_one_deficit_86 G sat order mass cap uv du dv bad size
  let N (x : V) := G.neighborFinset x
  let R : Finset V := {u,v}
  let C := (N u∪N v)\R
  let U := (N u).erase v
  let B := (N v).erase u
  obtain ⟨fc,cc,cd,row,_,cost⟩ := one_deficit_rows G ht order mass cap uv du dv bad size df
  change F.card=8 at fc
  change C.card=12 at cc
  change (∑ x∈C,(8-G.degree x))=1 at cd
  change ∀ x∈C,1+(mask G C x).card+(mask G F x).card=G.degree x at row
  change lossOn G univ (fun x => decide (x∈C))=38 at cost
  have core : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [C,R,U,B,N]
    by_cases xv : x=v
    · subst x; simp [C,R,U,B,N]
    simp [C,R,U,B,xu,xv]
  have neighSep : Disjoint (N u) (N v) := by simpa [mask,N] using mask_disjoint G ht univ uv
  have ub : Disjoint U B := neighSep.mono (erase_subset ..) (erase_subset ..)
  have oi (z t : V) : Independent G ((N z).erase t) :=
    fun x xm y ym => neighbor_independent G ht z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  obtain ⟨s,sf,_,_,_,_,_,hub⟩ := adjacent_sevens_four_common_center_86 G ht order mass cap uv du dv bad size df
  change ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ j=s at hub
  let J := mask G F s
  let I := F\insert s J
  let W := mask G C s
  have sj : s∉J := fun m => G.loopless.irrefl s ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have subJ : J⊆F := inter_subset_right
  have whole : insert s J∪I=F := union_sdiff_of_subset (insert_subset sf subJ)
  have pi : Disjoint (insert s J) I := disjoint_left.mpr fun _ p i => (mem_sdiff.mp i).2 p
  have jf : ∀ j∈J,G.Adj s j := fun _ m => (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have fcRow := residual_edge_frame G ht order cap uv du dv
  have parts : ∀ x∈F,mask G C x∪mask G F x=N x := fcRow.2.2.1
  have jc : J.card=4 := by
    let T := F.erase s
    have tt : Independent G T := fun x xm y ym h => (hub x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 h).elim (mem_erase.mp xm).1 (mem_erase.mp ym).1
    have p := volume_peel G T {s} (disjoint_singleton_right.mpr (show s∉T from notMem_erase _ _))
    have eq : T∪{s}=F := by ext z; simp [T]; grind
    have self : mask G {s} s=∅ := by ext; simp [mask]
    rw [eq,independent_zero G T tt,sum_singleton,self,card_empty,sum_singleton] at p
    have vol : (∑ x∈F,(mask G F x).card)=8 := by have h := FiveHighParts.induced_volume G F; rw [size] at h; exact h
    change _+0=0+2*J.card at p; omega
  have ic : I.card=3 := by change (F\insert s J).card=3; rw [card_sdiff_of_subset (insert_subset sf subJ),fc,card_insert_of_notMem sj,jc]
  have ws : W⊆C := inter_subset_right
  have iso (i) (im : i∈I) : mask G F i=∅ := by
    obtain ⟨if',off⟩ := mem_sdiff.mp im
    apply eq_empty_iff_forall_notMem.mpr
    intro j m
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
    have js := (hub i if' j (mem_inter.mp m).2 e).resolve_left (fun h => off (h ▸ mem_insert_self _ _))
    subst j
    exact off (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,if'⟩))
  have inC (i) (im : i∈I) : N i⊆C := by
    have h := parts i (mem_sdiff.mp im).1; rw [iso i im,union_empty] at h
    exact h ▸ (show mask G C i⊆C from inter_subset_right)
  have neigh (w) (wm : w∈W) : (mask G F w).card=1+(mask G I w).card := by
    have sub : mask G (insert s J) w={s} := by
      ext j; constructor
      · intro m
        rcases mem_insert.mp (mem_inter.mp m).2 with eq|h
        · exact mem_singleton.mpr eq
        · exact False.elim (neighbor_independent G ht s w j (mem_inter.mp wm).1 (mem_inter.mp h).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m; have e := mem_singleton.mp m; subst j
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1).symm,mem_insert_self _ _⟩
    have h := mask_add G w (insert s J) I pi
    rwa [whole,sub,card_singleton] at h
  have ds := fcRow.2.2.2.1 s sf
  change W.card+(J.card+(8-G.degree s))=8 at ds
  have sc : s∉C := fun m => mem_compl.mp sf (mem_sdiff.mp m).1
  have capS := cap s
  -- Move the star center onto the central side, then move its neighbor w off
  -- that side. Four central neighbors at w would already attain the target.
  have bound (w) (wm : w∈W) : (mask G C w).card≤3 := by
    let S := C∪{s}
    have singleton (t : V) : Independent G {t} := fun a am b bm => by
      rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl t
    have add := shift_into G C {s} (disjoint_singleton_right.mpr sc) (singleton s)
    simp only [sum_singleton,cost] at add
    change lossOn G univ (fun x => decide (x∈S))+2*G.degree s=38+4*W.card at add
    have ws' : w∈S := mem_union_left _ (ws wm)
    have move := shift_into G Sᶜ {w} (disjoint_singleton_right.mpr (fun h => mem_compl.mp h ws')) (singleton w)
    simp only [sum_singleton,loss_compl_side] at move
    have far : 34<lossOn G univ (fun x => decide (x∈Sᶜ∪{w})) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
    have all := mask_add G w S Sᶜ disjoint_compl_right
    rw [union_compl,show mask G univ w=N w by simp [mask,N],G.card_neighborFinset_eq_degree] at all
    have link : mask G {s} w={s} := inter_eq_right.mpr (singleton_subset_iff.mpr
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1).symm))
    have part := mask_add G w C {s} (disjoint_singleton_right.mpr sc)
    rw [link,card_singleton] at part
    change (mask G S w).card=(mask G C w).card+1 at part
    have := cap w; omega
  have stat (w) (wm : w∈W) : 2≤(mask G C w).card ∧ 2≤(mask G I w).card ∧
      (G.degree w=8 → (mask G C w).card=3 ∧ mask G I w=I) := by
    have d := single_le_sum (s:=C) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (ws wm)
    rw [cd] at d
    have r := row w (ws wm); rw [neigh w wm] at r
    have lim := card_le_card (show mask G I w⊆I from inter_subset_right)
    have k := bound w wm
    exact ⟨by omega,by omega,fun full => ⟨by omega,eq_of_subset_of_card_le inter_subset_right (by omega)⟩⟩
  have fullIso (w) (wm : w∈W) : ∃ i∈mask G I w,G.degree i=8 := by
    by_contra! none
    have sub : mask G I w⊆F := fun i im => (mem_sdiff.mp (mem_inter.mp im).2).1
    have h := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) sub
    have k := sum_le_sum (s:=mask G I w) (fun i im => show 1≤8-G.degree i by have := none i im; have := cap i; omega)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at k; have := (stat w wm).2.1; omega
  have incU : U⊆C := core ▸ subset_union_left
  have incB : B⊆C := core ▸ subset_union_right
  have su : ¬G.Adj u s := fun e => mem_compl.mp sf (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e))
  have sv : ¬G.Adj v s := fun e => mem_compl.mp sf (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e))
  have shared (r) (ne : r≠s) (no : ¬G.Adj r s) : ∃ z,G.Adj r z ∧ G.Adj s z := by
    obtain ⟨L,ix,iy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
    have one : L.card=1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp one
    exact ⟨z,cx.1 (by simp) (by simp) (by simpa using ix),cy.1 (by simp) (by simp) (by simpa using iy)⟩
  obtain ⟨x,ux,sx⟩ := shared u (fun e => sv (e ▸ uv.symm)) su
  obtain ⟨y,vy,sy⟩ := shared v (fun e => su (e ▸ uv)) sv
  have xu : x∈U := mem_erase.mpr ⟨fun e => sv (e ▸ sx.symm),(G.mem_neighborFinset _ _).mpr ux⟩
  have yb : y∈B := mem_erase.mpr ⟨fun e => su (e ▸ sy.symm),(G.mem_neighborFinset _ _).mpr vy⟩
  have xw : x∈W := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx,incU xu⟩
  have yw : y∈W := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sy,incB yb⟩
  have ne : x≠y := fun e => disjoint_left.mp ub (e ▸ xu) yb
  have both := sum_le_sum_of_subset (f:=fun z => 8-G.degree z)
    (insert_subset (incU xu) (singleton_subset_iff.mpr (incB yb)))
  rw [sum_pair ne,cd] at both
  have high : G.degree x=8 ∨ G.degree y=8 := by have := cap x; have := cap y; omega
  -- One of x,y is full and sees all three isolates. The other sees at
  -- least two, so they share a full isolate with eight central neighbors.
  obtain ⟨i,ix,iy,di⟩ : ∃ i,i∈mask G I x ∧ i∈mask G I y ∧ G.degree i=8 := by
    rcases high with hx|hy
    · obtain ⟨i,iy,di⟩ := fullIso y yw
      exact ⟨i,((stat x xw).2.2 hx).2.symm ▸ (mem_inter.mp iy).2,iy,di⟩
    · obtain ⟨i,ix,di⟩ := fullIso x xw
      exact ⟨i,ix,((stat y yw).2.2 hy).2.symm ▸ (mem_inter.mp ix).2,di⟩
  have holes : (C\N i).card=4 := by rw [card_sdiff_of_subset (inC i (mem_inter.mp ix).2),cc,G.card_neighborFinset_eq_degree,di]
  have avoid (w) (im : i∈mask G I w) : mask G C w⊆C\N i := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun zi =>
    neighbor_independent G ht w i z (mem_inter.mp im).1 (mem_inter.mp zm).1 ((G.mem_neighborFinset _ _).mp zi)⟩
  have opp (K L : Finset V) (e : K∪L=C) (ind : Independent G K) (w) (wk : w∈K) : mask G C w⊆L :=
    fun z zm => (mem_union.mp (e.symm ▸ (mem_inter.mp zm).2)).resolve_left
      (fun zk => ind w wk z zk ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1))
  -- Their central neighbors lie on opposite sides, all in the four holes.
  have count := card_le_card (union_subset (avoid x ix) (avoid y iy))
  rw [card_union_of_disjoint (ub.symm.mono (opp U B core (oi u v) x xu)
    (opp B U ((union_comm ..).trans core) (oi v u) y yb)),holes] at count
  have xl := (stat x xw).1; have yl := (stat y yw).1
  rcases high with hx|hy
  · have := ((stat x xw).2.2 hx).1; omega
  · have := ((stat y yw).2.2 hy).1; omega

#print axioms adjacent_sevens_four_cut_86

/-- Any counterexample with adjacent sevens has five through thirteen edges
among their common non-neighbors. -/
theorem adjacent_sevens_residual_range_maximal_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F : Set V)).edgeFinset.card
    5≤e ∧ e≤13 := by
  intro F e
  obtain ⟨lo,hi⟩ := adjacent_sevens_residual_range_86 G sat.prop order mass cap uv du dv bad
  change 4≤e at lo; change e≤13 at hi
  have ne : e≠4 := fun h => bad (adjacent_sevens_four_cut_86 G sat order mass cap uv du dv h)
  omega

#print axioms adjacent_sevens_residual_range_maximal_86
end Erdos23AdjacentNine
