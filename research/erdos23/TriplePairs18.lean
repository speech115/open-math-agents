import NineteenPairs85

/-! Repeated neighbourhoods of sizes three, two and two in the degree-five branch. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TriplePairs18

private abbrev Trace := Finset (Fin 3)
private def weight (r : Fin 3) (s : Trace) := 2*s.card + if r∈s then 1 else 0
private def compatible (K : Finset Trace) (s : Trace) := K.filter fun t => Disjoint s t
private def forced (r : Fin 3) (K : Finset Trace) (s : Trace) : Bool :=
  decide (((compatible K s).erase ∅).card < 6-weight r s)
private def allowed (r : Fin 3) (K : Finset Trace) (s : Trace) :=
  (compatible K s).filter fun t => !(forced r K s && forced r K t)

-- The 256 possible families of subsets of the three repeated classes.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem empty_family : ∀ (r : Fin 3) (K : Finset Trace),
    (∀ s∈K,weight r s≤6 ∧ 6-weight r s≤(allowed r K s).card) → K=∅ := by
  decide +kernel

open scoped Classical
open private N S symN fiberSum from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private tag complementary same_traces from NineteenPairs85
open private unique_uncovered repeated_class_size from ContactBudget85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Seven vertices in three repeated classes determine a unique class of weight three. -/
private theorem triple_weight (P : Finset V) (pc : P.card=7)
    (jc : (P.image (N G)).card=3)
    (multiple : ∀ Y∈P.image (N G),2≤(P.filter fun x => N G x=Y).card) :
    ∃ T∈P.image (N G),∀ Y∈P.image (N G),
      (P.filter fun x => N G x=Y).card=2+(if Y=T then 1 else 0) := by
  classical
  let J := P.image (N G)
  let f := fun Y => (P.filter fun x => N G x=Y).card
  have sum := fiberSum G P
  change (∑ Y∈J,f Y)=P.card at sum
  change J.card=3 at jc
  change ∀ Y∈J,2≤f Y at multiple
  obtain ⟨T,tm,three⟩ : ∃ T∈J,3≤f T := by
    by_contra! h
    have z := sum_le_sum (s:=J) (fun y m => Nat.le_of_lt_succ (h y m))
    rw [sum_const,Nat.nsmul_eq_mul,jc,sum,pc] at z; omega
  have tail := sum_erase_add J f tm
  rw [sum,pc] at tail
  have lo (Y) (m : Y∈J.erase T) := multiple Y (mem_of_mem_erase m)
  have minSum := sum_le_sum lo
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tm,jc] at minSum
  have eq3 : f T=3 := by omega
  have eqsum : (∑ _∈J.erase T,2)=∑ Y∈J.erase T,f Y := by
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tm,jc]; omega
  refine ⟨T,tm,fun Y ym => ?_⟩
  change f Y=_
  by_cases eq : Y=T
  · subst Y; simpa using eq3
  · simpa [eq] using ((sum_eq_sum_iff_of_le lo).mp eqsum Y (mem_erase.mpr ⟨eq,ym⟩)).symm

private theorem tag_weight (P : Finset V) (T : Finset V)
    (classes : ∀ Y∈P.image (N G),(P.filter fun x => N G x=Y).card=2+(if Y=T then 1 else 0))
    (x : V) : (mask G P x).card=2*(tag G P x).card+(if T∈tag G P x then 1 else 0) := by
  classical
  let D := mask G P x
  have each (Y) (ym : Y∈tag G P x) : (D.filter fun v => N G v=Y).card=2+(if Y=T then 1 else 0) := by
    obtain ⟨y,yt,rfl⟩ := mem_image.mp ym
    have eq : D.filter (fun v => N G v=N G y)=P.filter (fun v => N G v=N G y) := by
      apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
      intro v vm
      obtain ⟨vp,row⟩ := mem_filter.mp vm
      have xy := symN G (mem_inter.mp yt).1
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨symN G (row.symm ▸ xy),vp⟩,row⟩
    rw [eq]; exact classes _ (mem_image_of_mem _ (mem_inter.mp yt).2)
  have count := fiberSum G D
  change (∑ Y∈tag G P x,(D.filter fun v => N G v=Y).card)=D.card at count
  rw [sum_congr rfl each,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at count
  simpa using count.symm

/-- If all full singletons see two lows, seven repeated vertices in three classes
leave no full singleton at all. -/
theorem no_double_contact_family (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (p : V) (lc : L.card=4) (sub : L⊆B) (pl : p∈L) (dp : G.degree p=5)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (dl : ∀ l∈L,G.degree l≤7) (full : ∀ x∈B\L,G.degree x=8)
    (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (pc : Bᶜ.card=7) (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card=3)
    (multiple : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),2≤(Bᶜ.filter fun x => G.neighborFinset x=Y).card) :
    B\L=∅ := by
  classical
  let P := Bᶜ
  let U := B\L
  let J := P.image (N G)
  let H := mask G U
  let raw := tag G P
  change J.card=3 at jc
  change ∀ x∈U,(mask G L x).card=2 at two
  obtain ⟨T,tm,classes⟩ := triple_weight G P pc jc multiple
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=3 by simpa using jc)
  let label (Y : Finset V) : Fin 3 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  let r := label T
  let Q := fun x => (raw x).image label
  let K := U.image Q
  have inJ (x) : raw x⊆J := image_subset_image inter_subset_right
  have recover (x y) (eq : Q x=Q y) : raw x=raw y := by
    have step (a b) (ab : Q a⊆Q b) : raw a⊆raw b := by
      intro v vm
      obtain ⟨w,wm,we⟩ := mem_image.mp (ab (mem_image_of_mem label vm))
      exact inj (inJ b wm) (inJ a vm) we ▸ wm
    exact Subset.antisymm (step x y eq.le) (step y x eq.ge)
  have degrees (x) (xm : x∈U) : (H x).card + weight r (Q x)=6 := by
    have incl : Set.InjOn label (raw x) := inj.mono (inJ x)
    have code : r∈Q x ↔ T∈raw x := by
      refine ⟨fun m => ?_,mem_image_of_mem label⟩
      obtain ⟨w,wm,we⟩ := mem_image.mp m
      exact inj (inJ x wm) tm we ▸ wm
    have acc := tag_weight G P T classes x
    change (mask G P x).card=2*(raw x).card+_ at acc
    have eqw : weight r (Q x)=(mask G P x).card := by
      rw [weight,if_congr code rfl rfl,show (Q x).card=(raw x).card from card_image_of_injOn incl,acc]
    have first := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at first
    have second := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
      full x xm,first] at second
    change 8=2+(H x).card+(mask G P x).card at second
    rw [eqw]; omega
  have separate (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro k kx ky
    obtain ⟨a,am,ak⟩ := mem_image.mp kx
    obtain ⟨b,bm,bk⟩ := mem_image.mp ky
    have ab := inj (inJ x am) (inJ y bm) (ak.trans bk.symm)
    obtain ⟨u,ux,ua⟩ := mem_image.mp am
    obtain ⟨v,vy,vb⟩ := mem_image.mp bm
    have xu := symN G (mem_inter.mp ux).1
    rw [ua.trans (ab.trans vb.symm)] at xu
    exact neighbor_independent G sat.prop v x y xu (symN G (mem_inter.mp vy).1) xy
  have distinct (x) (xm : x∈U) : Set.InjOn Q (H x) := by
    intro a am b bm eq
    obtain ⟨ax,au⟩ := mem_inter.mp am
    obtain ⟨bx,bu⟩ := mem_inter.mp bm
    have ar := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp ax) (two x xm) (two a au)
    have br := complementary G sat.prop L lc ((G.mem_neighborFinset _ _).mp bx) (two x xm) (two b bu)
    exact same_traces G sat B L lc two unique au bu (ar.trans br.symm) (recover a b eq)
  have comp (x y) (ym : y∈H x) : Q y∈compatible K (Q x) :=
    mem_filter.mpr ⟨mem_image_of_mem Q (mem_inter.mp ym).2,
      separate x y ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)⟩
  have must (x) (xm : x∈U) (f : forced r K (Q x)=true) : ∃ y∈H x,Q y=∅ := by
    by_contra! no
    have subH : (H x).image Q⊆(compatible K (Q x)).erase ∅ := by
      intro t m
      obtain ⟨y,ym,rfl⟩ := mem_image.mp m
      exact mem_erase.mpr ⟨(no y ym).ne_empty,comp x y ym⟩
    have bound := card_le_card subH
    rw [card_image_of_injOn (distinct x xm)] at bound
    have deg := degrees x xm
    simp only [forced,decide_eq_true_eq] at f
    omega
  have inside (v) (empty : Q v=∅) : N G v⊆B := by
    intro w wm
    by_contra off
    have m : label (N G w)∈Q v := mem_image_of_mem label (mem_image_of_mem (N G) (mem_inter.mpr ⟨wm,mem_compl.mpr off⟩))
    rw [empty] at m; exact notMem_empty _ m
  have legal (x) (xm : x∈U) (y) (ym : y∈H x) : Q y∈allowed r K (Q x) := by
    apply mem_filter.mpr
    refine ⟨comp x y ym,?_⟩
    by_cases fx : forced r K (Q x)=true
    · by_cases fy : forced r K (Q y)=true
      · obtain ⟨a,am,ae⟩ := must x xm fx
        obtain ⟨b,bm,be⟩ := must y (mem_inter.mp ym).2 fy
        have eq := unique_uncovered G sat.prop B L p lc sub pl dp unique dl full two a b
          (mem_inter.mp am).2 (mem_inter.mp bm).2 (inside a ae) (inside b be)
        subst b
        exact False.elim (neighbor_independent G sat.prop x y a (mem_inter.mp ym).1 (mem_inter.mp am).1
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1))
      · simp [fy]
    · simp [fx]
  have empty := empty_family r K (by
    intro s sm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    have subset : (H x).image Q⊆allowed r K (Q x) := by
      intro t m; obtain ⟨y,ym,rfl⟩ := mem_image.mp m; exact legal x xm y ym
    have bound := card_le_card subset
    rw [card_image_of_injOn (distinct x xm)] at bound
    have deg := degrees x xm
    exact ⟨by omega,by omega⟩)
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x xm =>
    notMem_empty (Q x) (empty ▸ (mem_image_of_mem Q xm : Q x∈K))

#print axioms no_double_contact_family

/-- At eighteen types with seven repeated vertices, the unique low edge joins
the degree-five vertex to a degree-seven vertex. Every repeated vertex sees at
most one low and the two remaining incidence profiles are exact. -/
theorem eighteen_triple_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
    let A := Bᶜ.filter fun x => (G.neighborFinset x∩L).card=1
    (G.induce (L : Set V)).edgeFinset.card=1 ∧ (∃ v,G.Adj p v ∧ G.degree v=7) ∧
      (∀ v∈Bᶜ,(G.neighborFinset v∩L).card≤1) ∧
      ((M.card=1 ∧ A.card=3) ∨ (M.card=2 ∧ A.card=4)) := by
  classical
  intro B L M A
  let U := B\L
  let P := Bᶜ
  let J := P.image (N G)
  let e := (G.induce (L : Set V)).edgeFinset.card
  let d := fun x => (mask G L x).card
  let n := ∑ x∈P,d x
  change P.card=7 at pc
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨zero,cases⟩ := NineteenPairs85.eighteen_types_frontier_85 G sat order mass cap types p dp bad
  change e=0 → M.card=0 at zero
  have first : J.card=3 ∧ 2*e+M.card≤4 := by
    rcases cases with h|h
    · exact ⟨h.2.1,h.2.2.1⟩
    · exact False.elim ((by omega : P.card≠8) h.1)
  obtain ⟨lc,sub,_,vol⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*e+2*U.card+n=26+M.card at vol
  have uc : U.card=11 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have full (x) (xm : x∈U) : G.degree x=8 := by
    have h := cap x; by_contra off
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have contacts (x) (xm : x∈U) : 1≤d x ∧ d x≤2 ∧ (d x=1 → ∃ v,G.Adj p v ∧ G.degree v=7) := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x (full x xm)
      (mem_filter.mp (mem_sdiff.mp xm).1).2 bad
    change 1≤_ ∧ _≤2 ∧ _ at h
    rw [show (N G x).filter (fun i => G.degree i<8)=mask G L x by ext i; simp [L,mask]] at h
    exact h
  have has : M.Nonempty := by
    by_contra h
    have two (x) (xm : x∈U) : (mask G L x).card=2 := by
      have rr := contacts x xm
      have off : d x≠1 := fun o => h ⟨x,mem_filter.mpr ⟨xm,o⟩⟩
      change d x=2; omega
    have empty := no_double_contact_family G sat B L p lc sub (mem_filter.mpr ⟨mem_univ _,by omega⟩) dp
      (fun _ m => (mem_filter.mp m).2) (fun _ m => Nat.le_of_lt_succ (mem_filter.mp m).2) full two pc first.1
      (repeated_class_size G P rfl)
    change U=∅ at empty
    rw [empty,card_empty] at uc; omega
  obtain ⟨x,xm⟩ := has
  have incident := (contacts x (mem_filter.mp xm).1).2.2 (mem_filter.mp xm).2
  have pos := card_pos.mpr (show M.Nonempty from ⟨x,xm⟩)
  have ec : e=1 := by by_cases h : e=0 <;> omega
  have tight := NineteenPairs85.disjoint_replacement_budget_85 G sat order mass cap
    (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1 bad
  change 2*M.card≤A.card at tight
  have single (v) (vm : v∈P) : d v≤1 := by
    by_contra! more
    have count := sum_le_sum (s:=P) (fun w (_ : w∈P) => show
      (if d w=1 then 1 else 0)+(if w=v then 2 else 0)≤d w by
        by_cases eq : w=v
        · subst w; simp [show d v≠1 by omega]; omega
        · simp [eq]; split <;> omega)
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_ite_eq',if_pos vm] at count
    change A.card+2≤n at count
    omega
  have ac : A.card=n := by
    change (P.filter fun x => d x=1).card=∑ x∈P,d x
    have eq := sum_congr (s₁:=P) rfl (fun w (wm : w∈P) => show (if d w=1 then 1 else 0)=d w by
      have one := single w wm
      split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using eq
  exact ⟨ec,incident,single,by omega⟩

#print axioms eighteen_triple_frontier_85

-- The maximum size of an antichain in the Boolean lattice on three points.
set_option maxRecDepth 65536 in
private theorem trace_width : ∀ K : Finset Trace,
    (∀ s∈K,∀ t∈K,s⊆t → s=t) →
    K.card≤3 ∧ (∀ j : Fin 3,(∀ s∈K,j∉s) → K.card≤2) := by
  decide +kernel

/-- Common neighbours with the same low trace see equally many vertices in D.
If D has at most three distinct rows outside L, their traces on D form an antichain. -/
private theorem common_width (W D L : Finset V) (R : Finset V)
    (unique : ∀ x∈W,∀ y,N G y=N G x → y=x)
    (outside : ∀ x∈W,x∉L)
    (lows : ∀ x∈W,mask G L x=R)
    (cover : ∀ x∈W,N G x⊆L∪D)
    (size : ∀ x∈W,(mask G D x).card=6)
    (rows : (D.image (fun v => N G v\L)).card≤3) :
    W.card≤3 ∧ ((∃ v∈D,∀ w∈W,¬G.Adj w v) → W.card≤2) := by
  classical
  let row := fun v => N G v\L
  let J := D.image row
  let idx : ↥J ↪ Fin 3 := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card ↥J≤3 by simpa using rows))
  let label (v : V) : Fin 3 := if h : row v∈J then idx ⟨row v,h⟩ else 0
  let Q := fun w => (mask G D w).image label
  let K := W.image Q
  have same (a b) (am : a∈D) (bm : b∈D) (eq : label a=label b) : row a=row b := by
    have ma : row a∈J := mem_image_of_mem _ am
    have mb : row b∈J := mem_image_of_mem _ bm
    simp only [label,dif_pos ma,dif_pos mb] at eq
    exact congrArg Subtype.val (idx.injective eq)
  have recover (x y) (xm : x∈W) (ym : y∈W) (sub : Q x⊆Q y) : x=y := by
    have incl : mask G D x⊆mask G D y := by
      intro v vm
      obtain ⟨w,wm,eq⟩ := mem_image.mp (sub (mem_image_of_mem label vm))
      have vw := same w v (mem_inter.mp wm).2 (mem_inter.mp vm).2 eq
      have h : y∈row w := mem_sdiff.mpr ⟨symN G (mem_inter.mp wm).1,outside y ym⟩
      rw [vw] at h
      exact mem_inter.mpr ⟨symN G (mem_sdiff.mp h).1,(mem_inter.mp vm).2⟩
    have masks := eq_of_subset_of_card_le incl ((size y ym).le.trans (size x xm).ge)
    have split (a) (m : a∈W) : N G a=mask G L a∪mask G D a := by
      change N G a=N G a∩L∪(N G a∩D)
      rw [←inter_union_distrib_left,inter_eq_left.mpr (cover a m)]
    exact unique y ym x (by rw [split x xm,split y ym,lows x xm,lows y ym,masks])
  have inj : Set.InjOn Q W := fun _ xm _ ym e => recover _ _ xm ym e.le
  have card : K.card=W.card := card_image_of_injOn inj
  have width := trace_width K (by
    intro s sm t tm sub
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    obtain ⟨y,ym,rfl⟩ := mem_image.mp tm
    rw [recover x y xm ym sub])
  refine ⟨card ▸ width.1,?_⟩
  rintro ⟨v,vm,no⟩
  rw [←card]
  apply width.2 (label v)
  intro s sm hv
  obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
  obtain ⟨u,um,eq⟩ := mem_image.mp hv
  have uv := same u v (mem_inter.mp um).2 vm eq
  have m : x∈row u := mem_sdiff.mpr ⟨symN G (mem_inter.mp um).1,outside x xm⟩
  rw [uv] at m
  exact no x xm (((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1).symm)

open private F from Deficit85
open private single_edge_on from SixSingletons85

/-- The sole low neighbour of x is one endpoint of a low edge. At the other
endpoint a repeated class has the same full neighbours as x. -/
private theorem exchange (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (floor : ∀ i,5≤G.degree i) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (L : Finset V) (defL : L=univ.filter fun v => G.degree v<8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,N G y=N G x → y=x)
    (one : (mask G L x).card=1) :
    ∃ i∈L,∃ z∈L,G.Adj i z ∧ mask G L x={i} ∧
      ∃ T : Finset V,2≤T.card ∧ T⊆(S G)ᶜ ∧
        ∀ v∈T,mask G L v={z} ∧ N G v\L=N G x\L := by
  classical
  obtain ⟨i,sole⟩ := card_eq_one.mp one
  have h : i∈mask G L x := sole.symm ▸ mem_singleton_self i
  obtain ⟨ix,il⟩ := mem_inter.mp h
  have erase : (N G x).erase i=N G x\L := by
    ext v
    rw [mem_erase,mem_sdiff]
    constructor
    · rintro ⟨ne,m⟩
      exact ⟨m,fun vl => ne (mem_singleton.mp (sole ▸ (mem_inter.mpr ⟨m,vl⟩ : v∈mask G L x)))⟩
    · rintro ⟨m,vl⟩
      exact ⟨fun e => vl (e ▸ il),m⟩
  have clean (v) (vm : v∈(N G x).erase i) : G.degree v=8 := by
    have off := (mem_sdiff.mp (erase ▸ vm)).2
    have upper := cap v
    rw [defL] at off
    simp only [mem_filter,mem_univ,true_and,not_lt] at off
    omega
  obtain ⟨z,dz,iz,_,_,many⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x i dx
    (floor i) ix clean unique bad
  rw [erase] at many
  let T := F G (insert z (N G x\L))
  have zl : z∈L := defL ▸ mem_filter.mpr ⟨mem_univ _,dz⟩
  refine ⟨i,il,z,zl,iz,sole,T,many,?_,?_⟩
  · intro v vm
    apply mem_compl.mpr
    intro single
    have sub : T⊆{v} := fun t tm => mem_singleton.mpr ((mem_filter.mp single).2 t
      ((mem_filter.mp tm).2.trans (mem_filter.mp vm).2.symm))
    have h := (card_le_card sub).trans_eq (card_singleton v)
    change 2≤T.card at many; omega
  · intro v vm
    have row := (mem_filter.mp vm).2
    constructor
    · change N G v∩L={z}
      rw [row]; ext a; by_cases eq : a=z
      · subst a; simp [zl]
      · simp [eq]
    · rw [row]; ext a; by_cases eq : a=z
      · subst a; simp [zl]
      · simp [eq]

/-- For eighteen neighbourhood types, the profile with one triple and two
pairs admits a cut leaving at most seventeen monochromatic edges. -/
theorem eighteen_triple_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (pc : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ.card=7) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let P := Bᶜ
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let A := P.filter fun v => (mask G L v).card=1
  let D := P∪M
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨ec,⟨t,pt,dt⟩,low,counts⟩ := eighteen_triple_frontier_85 G sat order mass cap types p dp pc bad
  change (M.card=1 ∧ A.card=3) ∨ (M.card=2 ∧ A.card=4) at counts
  change ∀ v∈P,(mask G L v).card≤1 at low
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change P.card=7 at pc
  have uc : U.card=11 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have full (x) (xm : x∈U) : G.degree x=8 := by
    have h := cap x; by_contra off
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have contacts (v) (vm : v∈U) : 1≤(mask G L v).card ∧ (mask G L v).card≤2 := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v (full v vm)
      (mem_filter.mp (mem_sdiff.mp vm).1).2 bad
    change 1≤_ ∧ _≤2 ∧ _ at h
    rw [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] at h
    exact ⟨h.1,h.2.1⟩
  have repl (v) (vm : v∈M) := exchange G sat order mass cap floor bad L rfl v
    (full v (mem_filter.mp vm).1) (mem_filter.mp (mem_sdiff.mp (mem_filter.mp vm).1).1).2 (mem_filter.mp vm).2
  let E : Finset V := {p,t}
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have tl : t∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have es : E⊆L := insert_subset pl (singleton_subset_iff.mpr tl)
  have esz : E.card=2 := card_pair pt.ne
  obtain ⟨a,al,b,bl,_,edge⟩ := single_edge_on G L ec
  have ends (i) (il : i∈L) (z) (zl : z∈L) (iz : G.Adj i z) : i∈E := by
    rcases (edge p pl t tl).mp pt with ⟨pa,tb⟩|⟨pb,ta⟩ <;>
      rcases (edge i il z zl).mp iz with ⟨ia,_⟩|⟨ib,_⟩ <;> simp only [E,mem_insert,mem_singleton] <;> grind
  obtain ⟨c,d,cd,rdef⟩ := card_eq_two.mp (show (L\E).card=2 by rw [card_sdiff_of_subset es,lc,esz])
  let R : Finset V := {c,d}
  have cm : c∈L\E := rdef.symm ▸ mem_insert_self _ _
  have dm : d∈L\E := rdef.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have deg7 (v) (vm : v∈L\E) : G.degree v=7 := by
    obtain ⟨only,zero,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
    have ne : v≠p := fun eq => (mem_sdiff.mp vm).2 (eq ▸ mem_insert_self _ _)
    have no5 : G.degree v≠5 := fun m => ne (only v m)
    have no6 : G.degree v≠6 := fun m => notMem_empty v
      (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ v,m⟩ : v∈univ.filter fun i => G.degree i=6))
    have lb := floor v
    have ub : G.degree v<8 := (mem_filter.mp (mem_sdiff.mp vm).1).2
    omega
  let Z := N G c∪N G d
  let W := N G c∩N G d
  let X := P∩Z
  have hit (v) (vm : v∈Z) : ∃ l∈L\E,l∈N G v := by
    rcases mem_union.mp vm with h|h
    · exact ⟨c,cm,symN G h⟩
    · exact ⟨d,dm,symN G h⟩
  have zoff (v) (vm : v∈Z) : v∉L := by
    obtain ⟨l,lm,lv⟩ := hit v vm
    exact fun vl => (mem_sdiff.mp lm).2 (ends l (mem_sdiff.mp lm).1 v vl ((G.mem_neighborFinset _ _).mp lv).symm)
  have avoids (v i) (ie : i∈E) (sole : mask G L v={i}) : v∉Z := by
    intro vm
    obtain ⟨l,lm,lv⟩ := hit v vm
    have eq : l=i := mem_singleton.mp (sole ▸ (mem_inter.mpr ⟨lv,(mem_sdiff.mp lm).1⟩ : l∈mask G L v))
    exact (mem_sdiff.mp lm).2 (eq ▸ ie)
  have moff (v) (vm : v∈M) : v∉Z := by
    obtain ⟨i,il,z,zl,iz,sole,_⟩ := repl v vm
    exact avoids v i (ends i il z zl iz) sole
  have xA : X⊆A := by
    intro v vm
    obtain ⟨vp,vz⟩ := mem_inter.mp vm
    obtain ⟨l,lm,lv⟩ := hit v vz
    have pos := card_pos.mpr (show (mask G L v).Nonempty from ⟨l,mem_inter.mpr ⟨lv,(mem_sdiff.mp lm).1⟩⟩)
    exact mem_filter.mpr ⟨vp,Nat.le_antisymm (low v vp) pos⟩
  have budget : X.card+2≤A.card := by
    obtain ⟨v,vm⟩ := card_pos.mp (show 0<M.card by omega)
    obtain ⟨i,il,z,zl,iz,_,T,tc,ts,rt⟩ := repl v vm
    have ze := ends z zl i il iz.symm
    have ta : T⊆A := by
      intro w wm
      apply mem_filter.mpr
      exact ⟨ts wm,by rw [(rt w wm).1,card_singleton]⟩
    have dis : Disjoint X T := Finset.disjoint_left.mpr fun w wx wt =>
      avoids w z ze (rt w wt).1 (mem_inter.mp wx).2
    have sz := card_le_card (union_subset xA ta)
    rw [card_union_of_disjoint dis] at sz; omega
  have coverZ : Z⊆(U\M)∪X := by
    intro v vm
    by_cases rep : v∈P
    · exact mem_union_right _ (mem_inter.mpr ⟨rep,vm⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨notMem_compl.mp rep,zoff v vm⟩,
        fun m => moff v m vm⟩)
  have count := card_le_card coverZ |>.trans (card_union_le _ _)
  rw [card_sdiff_of_subset (filter_subset _ _ : M⊆U),uc] at count
  change Z.card≤11-M.card+X.card at count
  have total := card_union_add_card_inter (N G c) (N G d)
  change Z.card+W.card=(N G c).card+(N G d).card at total
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,deg7 c cm,deg7 d dm] at total
  have rsz : R.card=2 := card_pair cd
  have rs (v) (vm : v∈W) : R⊆mask G L v := by
    exact insert_subset (mem_inter.mpr ⟨symN G (mem_inter.mp vm).1,(mem_sdiff.mp cm).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G (mem_inter.mp vm).2,(mem_sdiff.mp dm).1⟩))
  have wu (v) (vm : v∈W) : v∈U := by
    have lb := (card_le_card (rs v vm)); rw [rsz] at lb
    have vp : v∉P := fun m => by have h := low v m; omega
    exact mem_sdiff.mpr ⟨notMem_compl.mp vp,zoff v (mem_union_left _ (mem_inter.mp vm).1)⟩
  have wr (v) (vm : v∈W) : mask G L v=R :=
    (eq_of_subset_of_card_le (rs v vm) ((contacts v (wu v vm)).2.trans_eq rsz.symm)).symm
  have coverW (v) (vm : v∈W) : N G v⊆L∪D := by
    intro w wv
    by_contra off
    have wl : w∉L := fun m => off (mem_union_left _ m)
    have wd : w∉D := fun m => off (mem_union_right _ m)
    have wp : w∉P := fun m => wd (mem_union_left _ m)
    have wm : w∉M := fun m => wd (mem_union_right _ m)
    have us : w∈U := mem_sdiff.mpr ⟨notMem_compl.mp wp,wl⟩
    have one : (mask G L w).card≠1 := fun h => wm (mem_filter.mpr ⟨us,h⟩)
    have two : (mask G L w).card=2 := by have h := contacts w us; omega
    have subset : mask G L w⊆E := by
      intro l lm
      by_contra le
      have ml : l∈L\E := mem_sdiff.mpr ⟨(mem_inter.mp lm).2,le⟩
      have lv := (mem_inter.mp (rs v vm (rdef ▸ ml))).1
      exact neighbor_independent G sat.prop v w l wv lv ((G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1)
    have eq := eq_of_subset_of_card_le subset (two ▸ esz.le)
    have pe : p∈mask G L w := eq.symm ▸ mem_insert_self _ _
    have te : t∈mask G L w := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G sat.prop w p t (mem_inter.mp pe).1 (mem_inter.mp te).1 pt
  have disLD : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro v vl vd
    rcases mem_union.mp vd with vp|vm
    · exact mem_compl.mp vp (sub vl)
    · exact (mem_sdiff.mp (mem_filter.mp vm).1).2 vl
  have size (v) (vm : v∈W) : (mask G D v).card=6 := by
    have acc := mask_add G v L D disLD
    have all : mask G (L∪D) v=N G v := inter_eq_left.mpr (coverW v vm)
    rw [all,G.card_neighborFinset_eq_degree,full v (wu v vm),wr v vm,rsz] at acc; omega
  let row := fun v => N G v\L
  have codes : D.image row⊆P.image row := by
    intro s sm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp sm
    rcases mem_union.mp vm with vp|mm
    · exact mem_image_of_mem _ vp
    · obtain ⟨_,_,_,_,_,_,T,tc,ts,rt⟩ := repl v mm
      obtain ⟨u,um⟩ := card_pos.mp (show 0<T.card by omega)
      exact mem_image.mpr ⟨u,ts um,(rt u um).2⟩
  have jc : (P.image (N G)).card=3 := by
    rcases (NineteenPairs85.eighteen_types_frontier_85 G sat order mass cap types p dp bad).2 with h|h
    · exact h.2.1
    · exact False.elim ((by omega : P.card≠8) h.1)
  have small : (D.image row).card≤3 := by
    have eq : P.image row=(P.image (N G)).image (fun Y => Y\L) := by rw [image_image]; rfl
    exact (card_le_card codes).trans (eq ▸ card_image_le.trans_eq jc)
  have width := common_width G W D L R (fun v m => (mem_filter.mp (mem_sdiff.mp (wu v m)).1).2)
    (fun v m => (mem_sdiff.mp (wu v m)).2) wr coverW size small
  by_cases hx : X.Nonempty
  · obtain ⟨x,xm⟩ := hx
    have bound := width.2 ⟨x,mem_union_left _ (mem_inter.mp xm).1,by
      intro w wm wx
      obtain ⟨l,lm,lx⟩ := hit x (mem_inter.mp xm).2
      have lw := (mem_inter.mp (rs w wm (rdef ▸ lm))).1
      exact neighbor_independent G sat.prop w x l ((G.mem_neighborFinset _ _).mpr wx) lw
        ((G.mem_neighborFinset _ _).mp lx)⟩
    omega
  · have zero : X.card=0 := by simp [not_nonempty_iff_eq_empty.mp hx]
    omega

#print axioms eighteen_triple_cut_85

/-- An obstruction with eighteen types must have exactly four repeated
classes, each of size two. -/
theorem eighteen_only_pairs_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let P := Bᶜ
    let J := P.image (fun v => G.neighborFinset v)
    P.card=8 ∧ J.card=4 ∧ ∀ Y∈J,(P.filter fun v => G.neighborFinset v=Y).card=2 := by
  classical
  intro B P J
  rcases (NineteenPairs85.eighteen_types_frontier_85 G sat order mass cap types p dp bad).2 with h|h
  · exact (bad (eighteen_triple_cut_85 G sat order mass cap types p dp h.1)).elim
  · obtain ⟨pc,jc,_,_⟩ := h
    change P.card=8 at pc
    change J.card=4 at jc
    have lb := repeated_class_size G P rfl
    have eq := fiberSum G P
    change (∑ Y∈J,(P.filter fun v => N G v=Y).card)=P.card at eq
    have total : (∑ _∈J,2)=∑ Y∈J,(P.filter fun v => N G v=Y).card := by
      rw [sum_const,Nat.nsmul_eq_mul,jc,eq,pc]
    exact ⟨pc,jc,fun Y ym => ((sum_eq_sum_iff_of_le lb).mp total Y ym).symm⟩

#print axioms eighteen_only_pairs_85

end Erdos23AdjacentNine.TriplePairs18
