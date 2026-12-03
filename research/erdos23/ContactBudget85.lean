import SevenRows85

/-! Counting the repeated neighbourhoods required by a singleton with one low contact. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ContactBudget85
open private N S F symN fiberSum from Deficit85
open private mask mask_add internal_sum neighbor_independent FiveHighParts.induced_volume volume_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each singleton in M can replace its only L-neighbour i by an adjacent z in L.
Each replacement row occurs twice. At a fixed recipient y the only L-neighbour is z,
and the original row is determined by the choice of i adjacent to z. -/
private theorem replacement_count (M L A : Finset V) (k : ℕ)
    (Adef : A=(S G)ᶜ.filter fun y => (mask G L y).card=1)
    (single : M⊆S G) (bound : ∀ z∈L,(mask G L z).card≤k)
    (exchange : ∀ x∈M, ∃ i∈L, ∃ z∈L, G.Adj i z ∧ mask G L x={i} ∧
      2≤(F G (insert z ((N G x).erase i))).card) :
    2*M.card≤k*A.card := by
  classical
  have choice (x : V) : ∃ i z, x∈M → i∈L ∧ z∈L ∧ G.Adj i z ∧ mask G L x={i} ∧
      2≤(F G (insert z ((N G x).erase i))).card := by
    by_cases xm : x∈M
    · obtain ⟨i,hi,z,hz,h⟩ := exchange x xm
      exact ⟨i,z,fun _ => ⟨hi,hz,h⟩⟩
    · exact ⟨x,x,fun m => (xm m).elim⟩
  choose i z spec using choice
  let T (x : V) := F G (insert (z x) ((N G x).erase (i x)))
  have rowInfo (x) (xm : x∈M) (y) (yT : y∈T x) :
      mask G L y={z x} ∧ N G x=insert (i x) ((N G y).erase (z x)) := by
    obtain ⟨il,zl,iz,sole,_⟩ := spec x xm
    have ix : i x∈N G x := (mem_inter.mp (sole.symm ▸ mem_singleton_self (i x) : i x∈mask G L x)).1
    have zx : z x∉N G x := fun m => iz.ne (mem_singleton.mp (sole ▸ (mem_inter.mpr ⟨m,zl⟩ : z x∈mask G L x))).symm
    have row := (mem_filter.mp yT).2
    constructor
    · ext v
      change v∈N G y∩L ↔ v∈{z x}
      rw [row]
      constructor
      · intro vm
        obtain ⟨n,l⟩ := mem_inter.mp vm
        rcases mem_insert.mp n with eq|h
        · exact mem_singleton.mpr eq
        · exact (ne_of_mem_erase h (mem_singleton.mp (sole ▸ (mem_inter.mpr ⟨mem_of_mem_erase h,l⟩ : v∈mask G L x)))).elim
      · intro vm
        rw [mem_singleton.mp vm]; exact mem_inter.mpr ⟨mem_insert_self _ _,zl⟩
    · rw [row,erase_insert (fun m => zx (mem_of_mem_erase m)),insert_erase ix]
  have subsetA (x) (xm : x∈M) : T x⊆A := by
    intro y yt
    rw [Adef]
    apply mem_filter.mpr
    refine ⟨mem_compl.mpr ?_,by rw [(rowInfo x xm y yt).1,card_singleton]⟩
    intro sy
    have sub : T x⊆{y} := fun w wm => mem_singleton.mpr ((mem_filter.mp sy).2 w
      ((mem_filter.mp wm).2.trans (mem_filter.mp yt).2.symm))
    have small := (card_le_card sub).trans_eq (card_singleton y)
    have big : 2≤(T x).card := (spec x xm).2.2.2.2
    omega
  let H (y : V) := M.filter fun x => y∈T x
  have upper (y) (ym : y∈A) : (H y).card≤k := by
    rw [Adef] at ym
    obtain ⟨s,sole⟩ := card_eq_one.mp (show (mask G L y).card=1 from (mem_filter.mp ym).2)
    have sl : s∈L := (mem_inter.mp (sole.symm ▸ mem_singleton_self s : s∈mask G L y)).2
    have same (x) (xm : x∈H y) : z x=s := by
      obtain ⟨inM,yt⟩ := mem_filter.mp xm
      exact singleton_inj.mp ((rowInfo x inM y yt).1.symm.trans sole)
    have sub : (H y).image i⊆mask G L s := by
      intro w wm
      obtain ⟨x,xm,rfl⟩ := mem_image.mp wm
      obtain ⟨il,_,iz,_⟩ := spec x (mem_filter.mp xm).1
      rw [same x xm] at iz
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iz.symm,il⟩
    have inj : Set.InjOn i (H y) := by
      intro x xm w wm eq
      obtain ⟨inM,yt⟩ := mem_filter.mp xm
      obtain ⟨winM,wt⟩ := mem_filter.mp wm
      apply (mem_filter.mp (single winM)).2
      rw [(rowInfo x inM y yt).2,(rowInfo w winM y wt).2,eq,same x xm,same w wm]
    rw [←card_image_of_injOn inj]
    exact (card_le_card sub).trans (bound s sl)
  have counts (x) (xm : x∈M) : 2≤∑ y∈A, if y∈T x then 1 else 0 := by
    have h : A.filter (fun y => y∈T x)=T x := by ext y; exact mem_filter.trans ⟨And.right,fun m => ⟨subsetA x xm m,m⟩⟩
    rw [sum_boole, h]
    exact (spec x xm).2.2.2.2
  have boundSum := sum_le_sum counts
  rw [sum_comm] at boundSum
  have ub (y) (ym : y∈A) : (∑ x∈M, if y∈T x then 1 else 0)≤k := by simpa [H] using upper y ym
  exact (by simpa [Nat.mul_comm] using boundSum.trans (sum_le_sum ub))

private theorem induced_degree_bound (L : Finset V) (z : V) (zm : z∈L) :
    (mask G L z).card≤(G.induce (L : Set V)).edgeFinset.card := by
  classical
  let K := G.induce (L : Set V)
  let t : (L : Set V) := ⟨z,zm⟩
  have eq : ((K.neighborFinset t).map (Function.Embedding.subtype _))=mask G L z := by
    ext v
    constructor
    · intro vm
      obtain ⟨w,wm,rfl⟩ := mem_map.mp vm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp wm),w.property⟩
    · intro vm
      obtain ⟨n,l⟩ := mem_inter.mp vm
      exact mem_map.mpr ⟨⟨v,l⟩,(K.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp n),rfl⟩
  rw [←eq,card_map,K.card_neighborFinset_eq_degree]
  exact K.degree_le_card_edgeFinset t

/-- Counting all four low degrees in an obstruction. M is the set of full singletons
with one low neighbour, and A the repeated vertices with one low neighbour. -/
theorem low_contact_budget_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun i => G.degree i<8
    let U := B\L
    let P := Bᶜ
    let M := U.filter fun x => (G.neighborFinset x∩L).card=1
    let A := P.filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    L.card=4 ∧ L⊆B ∧
      2*M.card≤min 3 e * A.card ∧
      2*e+2*U.card+(∑ x∈P,(G.neighborFinset x∩L).card)=26+M.card := by
  classical
  intro B L U P M A e
  let d := fun v => (mask G L v).card
  obtain ⟨only,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  let J := univ.filter fun v => G.degree v=7
  have pj : p∉J := fun m => by have h := (mem_filter.mp m).2; change G.degree p=7 at h; omega
  have Ldef : L=insert p J := by
    ext v
    constructor
    · intro vm
      have dv : G.degree v<8 := (mem_filter.mp vm).2
      have no6 : G.degree v≠6 := fun h => notMem_empty v (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ v,h⟩ : v∈univ.filter fun i => G.degree i=6))
      by_cases h : G.degree v=5
      · exact mem_insert.mpr (.inl (only v h))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,show G.degree v=7 by have := floor v; omega⟩)
    · intro vm
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp vm with rfl|m
      · omega
      · have dv : G.degree v=7 := (mem_filter.mp m).2; omega
  change J.card=3 at three
  have lc : L.card=4 := by rw [Ldef,card_insert_of_notMem pj,three]
  have sub : L⊆B := fun v vm => mem_filter.mpr ⟨mem_univ _,FourContact85.all_low_rows_unique_at_five_85 G sat order mass cap types p dp bad v (mem_filter.mp vm).2⟩
  have volume : (∑ i∈L,G.degree i)=26 := by
    rw [Ldef,sum_insert pj,sum_congr (s₁:=J) rfl (fun v vm => (show G.degree v=7 from (mem_filter.mp vm).2)),sum_const,Nat.nsmul_eq_mul,three,dp]
  have full (x) (xm : x∉L) : G.degree x=8 := by
    have h := cap x
    by_contra off
    exact xm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have eq (x) : (N G x).filter (fun i => G.degree i<8)=mask G L x := by ext i; simp [L,mask]
  have single (x) (xm : x∈U) := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have row (x) (xm : x∈U) : 1≤d x ∧ d x≤2 := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap types p dp x
       (full x (mem_sdiff.mp xm).2) (single x xm) bad
    change 1≤_ ∧ _≤2 ∧ _ at h
    rw [eq] at h
    exact ⟨h.1,h.2.1⟩
  have exchange (x) (xm : x∈M) : ∃ i∈L,∃ z∈L,G.Adj i z ∧ mask G L x={i} ∧
      2≤(F G (insert z ((N G x).erase i))).card := by
    obtain ⟨xu,one⟩ := mem_filter.mp xm
    obtain ⟨i,sole⟩ := card_eq_one.mp (show (mask G L x).card=1 from one)
    have il := mem_inter.mp (sole.symm ▸ mem_singleton_self i : i∈mask G L x)
    have clean (v) (vm : v∈(N G x).erase i) : G.degree v=8 :=
      full v (fun vl => ne_of_mem_erase vm (mem_singleton.mp (sole ▸ (mem_inter.mpr ⟨mem_of_mem_erase vm,vl⟩ : v∈mask G L x))))
    obtain ⟨z,dz,iz,_,_,many⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x i
      (full x (mem_sdiff.mp xu).2) (floor i) il.1 clean (single x xu) bad
    exact ⟨i,il.2,z,mem_filter.mpr ⟨mem_univ _,dz⟩,iz,sole,many⟩
  have maxLow (z) (zm : z∈L) : d z≤min 3 e := by
    have part : mask G L z⊆L.erase z := fun v vm => mem_erase.mpr
      ⟨(G.mem_neighborFinset _ _ |>.mp (mem_inter.mp vm).1).ne.symm,(mem_inter.mp vm).2⟩
    have sz := card_le_card part
    rw [card_erase_of_mem zm,lc] at sz
    exact le_min sz (induced_degree_bound G L z zm)
  have pack := replacement_count G M L A (min 3 e) rfl
    (fun x xm => (mem_sdiff.mp (mem_filter.mp xm).1).1) maxLow exchange
  have rootSum : (∑ x∈U,d x)+M.card=2*U.card := by
    have term (x) (xm : x∈U) : d x+(if d x=1 then 1 else 0)=2 := by
      have r := row x xm
      split <;> omega
    have sum := sum_congr (s₁:=U) rfl term
    rw [sum_add_distrib,sum_boole,sum_const,Nat.nsmul_eq_mul] at sum
    have same : U.filter (fun x => d x=1)=M := by
      ext x
      dsimp only [M]
      rw [mem_filter,mem_filter]
      rfl
    simpa only [same,Nat.cast_id,Nat.mul_comm] using sum
  have total := internal_sum G univ L
  have degreeSum (x : V) : (mask G univ x).card=G.degree x := by simp [mask]
  change (∑ x,d x)=∑ x∈L,(mask G univ x).card at total
  simp_rw [degreeSum] at total
  have all := sum_add_sum_compl B d
  have split := sum_sdiff sub (f:=d)
  have ll := FiveHighParts.induced_volume G L
  change (∑ x∈L,d x)=2*e at ll
  change (∑ x∈U,d x)+(∑ x∈L,d x)=∑ x∈B,d x at split
  change (∑ x∈B,d x)+(∑ x∈P,d x)=∑ x,d x at all
  rw [volume] at total
  refine ⟨lc,sub,pack,?_⟩
  change 2*e+2*U.card+(∑ x∈P,d x)=26+M.card
  omega

#print axioms low_contact_budget_85

/-- With at most five repeated vertices, all low incidences go to full singletons.
Exactly five vertices must repeat, and each of the thirteen full singletons has
two low neighbours. -/
theorem few_repeats_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun i => G.degree i<8
    let U := B\L
    Bᶜ.card≤5 → Bᶜ.card=5 ∧ U.card=13 ∧ L.card=4 ∧ L⊆B ∧
      (G.induce (L : Set V)).edgeFinset.card=0 ∧
      (∀ x∈Bᶜ,(G.neighborFinset x∩L).card=0) ∧
      (∀ x∈U,(G.neighborFinset x∩L).card=2) := by
  classical
  intro B L U small
  let P := Bᶜ
  let d := fun x => (mask G L x).card
  let A := P.filter fun x => d x=1
  let M := U.filter fun x => d x=1
  let e := (G.induce (L : Set V)).edgeFinset.card
  obtain ⟨lc,sub,pack,account⟩ := low_contact_budget_85 G sat order mass cap types p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*M.card≤min 3 e*A.card at pack
  change 2*e+2*U.card+(∑ x∈P,d x)=26+M.card at account
  have cover : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  have size : U.card+L.card=B.card := by rw [show U=B\L from rfl,card_sdiff_of_subset sub]; exact Nat.sub_add_cancel (card_le_card sub)
  have aP : A.card≤P.card := card_le_card (filter_subset _ _)
  have aVol : A.card≤∑ x∈P,d x := by
    have lower := sum_le_sum (s:=P) (fun x (_ : x∈P) => show (if d x=1 then 1 else 0)≤d x by split <;> omega)
    simpa only [sum_boole,Nat.cast_id] using lower
  change P.card≤5 at small
  have emptyEdges : e=0 := by
    by_cases le : e≤2
    · have ub : min 3 e*A.card≤2*A.card := Nat.mul_le_mul_right _ ((min_le_right _ _).trans le)
      omega
    · have ub : min 3 e*A.card≤3*A.card := Nat.mul_le_mul_right _ (min_le_left _ _)
      omega
  rw [emptyEdges] at pack account
  simp only [Nat.min_zero,Nat.zero_mul] at pack account
  have zeroM : M=∅ := card_eq_zero.mp (by omega)
  have zeroP : (∑ x∈P,d x)=0 := by omega
  refine ⟨by change P.card=5; omega,by omega,lc,sub,emptyEdges,?_,?_⟩
  · intro x xm
    change x∈P at xm
    have h := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) xm
    change d x=0
    omega
  · intro x xm
    have sing := (mem_filter.mp (mem_sdiff.mp xm).1).2
    have dx : G.degree x=8 := by
      have h := cap x; by_contra off
      exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ x,by omega⟩)
    have rr := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap types p dp x dx sing bad
    change 1≤_ ∧ _≤2 ∧ _ at rr
    have eq : (N G x).filter (fun i => G.degree i<8)=mask G L x := by ext i; simp [L,mask]
    rw [eq] at rr
    have off : d x≠1 := fun one => notMem_empty x (zeroM ▸ (mem_filter.mpr ⟨xm,one⟩ : x∈M))
    change d x=2
    change 1≤d x ∧ d x≤2 ∧ _ at rr
    omega

#print axioms few_repeats_85

private theorem repeated_class_size (P : Finset V) (defP : P=(S G)ᶜ)
    (Y) (ym : Y∈P.image (N G)) : 2≤(P.filter fun x => N G x=Y).card := by
    classical
    obtain ⟨x,xp,rfl⟩ := mem_image.mp ym
    rw [defP] at xp ⊢
    obtain ⟨y,eq,ne⟩ : ∃ y,N G y=N G x ∧ y≠x := by
      by_contra! alone
      exact mem_compl.mp xp (mem_filter.mpr ⟨mem_univ _,alone⟩)
    have yp : y∈(S G)ᶜ := mem_compl.mpr (fun ys => ne ((mem_filter.mp ys).2 x eq.symm).symm)
    have inc : ({y,x}:Finset V)⊆(S G)ᶜ.filter (fun v => N G v=N G x) :=
      insert_subset (mem_filter.mpr ⟨yp,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨xp,rfl⟩))
    exact card_pair ne ▸ card_le_card inc

private theorem repeated_rows (P : Finset V) (defP : P=(S G)ᶜ) :
    2*(P.image (N G)).card≤P.card := by
  classical
  have two := repeated_class_size G P defP
  have h := sum_le_sum two
  rwa [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,fiberSum G] at h

omit [Fintype V] in
private theorem meet {X Y K : Finset V} (subX : X⊆K) (subY : Y⊆K)
    (large : K.card<X.card+Y.card) : ∃ v,v∈X ∧ v∈Y := by
  classical
  by_contra! off
  have dis := disjoint_left.mpr off
  have bound := card_le_card (union_subset subX subY)
  rw [card_union_of_disjoint dis] at bound
  omega

/-- In the equality case of the low-incidence count at most one full singleton
can have all its neighbours among the singletons. -/
private theorem unique_uncovered (tri : G.CliqueFree 3) (B L : Finset V) (p : V)
    (lc : L.card=4) (sub : L⊆B) (pl : p∈L) (dp : G.degree p=5)
    (unique : ∀ x∈B,∀ y,N G y=N G x → y=x)
    (dl : ∀ l∈L,G.degree l≤7)
    (full : ∀ x∈B\L,G.degree x=8) (two : ∀ x∈B\L,(mask G L x).card=2)
    (x y : V) (xm : x∈B\L) (ym : y∈B\L) (xb : N G x⊆B) (yb : N G y⊆B) : x=y := by
  classical
  let H (v : V) := N G v\L
  let R (v : V) := L\(mask G L v)
  have hsize (v) (vm : v∈B\L) : (H v).card=6 := by
    have eq : H v=N G v\(mask G L v) := by ext t; simp [H,mask]
    rw [eq,card_sdiff_of_subset (show mask G L v⊆N G v from inter_subset_left),two v vm,G.card_neighborFinset_eq_degree,full v vm]
  have rsize (v) (vm : v∈B\L) : (R v).card=2 := by
    rw [show R v=L\(mask G L v) from rfl,card_sdiff_of_subset (show mask G L v⊆L from inter_subset_right),two v vm,lc]
  have same (v) (vm : v∈B\L) (vb : N G v⊆B) (w) (wh : w∈H v) : mask G L w=R v := by
    obtain ⟨wv,wl⟩ := mem_sdiff.mp wh
    have wu : w∈B\L := mem_sdiff.mpr ⟨vb wv,wl⟩
    apply eq_of_subset_of_card_le _ ((rsize v vm).le.trans (two w wu).ge)
    intro i im
    obtain ⟨iw,il⟩ := mem_inter.mp im
    apply mem_sdiff.mpr
    refine ⟨il,fun iv => ?_⟩
    exact neighbor_independent G tri v w i wv (mem_inter.mp iv).1 ((G.mem_neighborFinset _ _).mp iw)
  have cover (v) (vm : v∈B\L) (vb : N G v⊆B) {i} (ir : i∈R v) : H v⊆N G i := by
    intro w wh
    exact symN G (mem_inter.mp ((same v vm vb w wh).symm ▸ ir : i∈mask G L w)).1
  have miss (v) (vm : v∈B\L) (vb : N G v⊆B) : R v⊆L.erase p := by
    intro i im
    refine mem_erase.mpr ⟨?_,(mem_sdiff.mp im).1⟩
    rintro rfl
    have le := card_le_card (cover v vm vb im)
    rw [hsize v vm,G.card_neighborFinset_eq_degree,dp] at le; omega
  have small : (L.erase p).card=3 := by rw [card_erase_of_mem pl,lc]
  obtain ⟨l,lx,ly⟩ := meet (miss x xm xb) (miss y ym yb) (by rw [small,rsize x xm,rsize y ym]; decide)
  have lcap := dl l (mem_sdiff.mp lx).1
  obtain ⟨w,wx,wy⟩ := meet (cover x xm xb lx) (cover y ym yb ly) (by rw [G.card_neighborFinset_eq_degree,hsize x xm,hsize y ym]; omega)
  have sameR := (same x xm xb w wx).symm.trans (same y ym yb w wy)
  obtain ⟨a,b,ab,abR⟩ := card_eq_two.mp (rsize x xm)
  have ax : a∈R x := abR.symm ▸ mem_insert_self _ _
  have bx : b∈R x := abR.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  let C := N G a∩N G b
  have ca : C.card≤6 := by
    by_contra! large
    have bound (v) (vr : v∈R x) : (N G v).card≤7 := (G.card_neighborFinset_eq_degree _).le.trans (dl v (mem_sdiff.mp vr).1)
    have eqA : C=N G a := eq_of_subset_of_card_le inter_subset_left ((bound a ax).trans large)
    have eqB : C=N G b := eq_of_subset_of_card_le inter_subset_right ((bound b bx).trans large)
    exact ab (unique b (sub (mem_sdiff.mp bx).1) a (eqA.symm.trans eqB))
  have hx : H x=C := eq_of_subset_of_card_le (subset_inter (cover x xm xb ax) (cover x xm xb bx)) (ca.trans_eq (hsize x xm).symm)
  have hy : H y=C := eq_of_subset_of_card_le (subset_inter (cover y ym yb (sameR ▸ ax)) (cover y ym yb (sameR ▸ bx))) (ca.trans_eq (hsize y ym).symm)
  apply unique y (mem_sdiff.mp ym).1 x
  ext t
  have hl := Finset.ext_iff.mp sameR t
  have hh := Finset.ext_iff.mp (hx.trans hy.symm) t
  simp only [R,H,mask,mem_sdiff,mem_inter] at hh hl
  tauto

/-- With seventeen or more globally unique rows, the degree-five case has a cut
losing at most seventeen edges. -/
theorem seventeen_singletons_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (many : 17≤(univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let P := Bᶜ
  let L := univ.filter fun i => G.degree i<8
  let U := B\L
  have total : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  change 17≤B.card at many
  obtain ⟨pc,uc,lc,sub,noL,clean,two⟩ := few_repeats_85 G sat order mass cap types p dp bad (show P.card≤5 by omega)
  change P.card=5 at pc
  change L.card=4 at lc
  change L⊆B at sub
  change (G.induce (L : Set V)).edgeFinset.card=0 at noL
  change ∀ v∈P,(mask G L v).card=0 at clean
  change ∀ v∈U,(mask G L v).card=2 at two
  have off (a) (am : a∈P) (i) (im : i∈L) : ¬G.Adj a i := by
    intro ai
    have pos : 0<(mask G L a).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ai,im⟩⟩
    rw [clean a am] at pos; omega
  have full (v) (vm : v∉L) : G.degree v=8 := by
    have dv := cap v
    by_contra h
    exact vm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  obtain ⟨a,ap,b,bp,ab⟩ : ∃ a∈P,∃ b∈P,G.Adj a b := by
    by_contra! none
    have ind : G.IsIndepSet (↑(P∪L) : Set V) := by
      intro a am b bm _ adj
      rcases mem_union.mp am with ap|al <;> rcases mem_union.mp bm with bp|bl
      · exact none a ap b bp adj
      · exact off a ap b bl adj
      · exact off b bp a al adj.symm
      · have pos : 0<(mask G L a).card := card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,bl⟩⟩
        have h := induced_degree_bound G L a al; omega
    have bound := ind.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    have dis : Disjoint P L := disjoint_left.mpr (fun _ pm lm => mem_compl.mp pm (sub lm))
    rw [card_union_of_disjoint dis,pc,lc] at bound; omega
  let J := P.image (N G)
  have num := repeated_rows G P rfl
  change 2*J.card≤P.card at num
  have ne : N G a≠N G b := by
    intro eq
    have m : b∈N G a := (G.mem_neighborFinset _ _).mpr ab
    rw [eq] at m
    exact (G.loopless.irrefl b) ((G.mem_neighborFinset _ _).mp m)
  have rows : ({N G a,N G b}:Finset (Finset V))=J := by
    apply eq_of_subset_of_card_le (insert_subset (mem_image_of_mem _ ap) (singleton_subset_iff.mpr (mem_image_of_mem _ bp)))
    rw [card_pair ne]; change J.card≤2; omega
  have which (v) (vp : v∈P) : N G v=N G a ∨ N G v=N G b := by
    have h : N G v∈J := mem_image_of_mem (N G) vp
    rw [←rows] at h
    simpa only [mem_insert,mem_singleton] using h
  let C := N G a∪N G b
  have inC : P⊆C := by
    intro v vp
    rcases which v vp with eq|eq
    · apply mem_union_right _; apply symN G; rw [eq]; exact (G.mem_neighborFinset _ _).mpr ab
    · apply mem_union_left _; apply symN G; rw [eq]; exact (G.mem_neighborFinset _ _).mpr ab.symm
  let W := (C∪L)ᶜ
  have wsize : 2≤W.card := by
    have h := card_union_le (N G a) (N G b)
    have q := card_union_le C L
    change C.card≤_ at h
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at h
    have m := cap a; have n := cap b
    rw [show W=(C∪L)ᶜ from rfl,card_compl,order]; omega
  have info (v) (vm : v∈W) : v∈U ∧ N G v⊆B := by
    have vc := mem_compl.mp vm
    have vb : v∈B := by
      by_contra no; exact vc (mem_union_left _ (inC (mem_compl.mpr no)))
    refine ⟨mem_sdiff.mpr ⟨vb,fun m => vc (mem_union_right _ m)⟩,?_⟩
    intro z zn
    by_contra no
    have vz := symN G zn
    rcases which z (mem_compl.mpr no) with eq|eq
    · exact vc (mem_union_left _ (mem_union_left _ (eq ▸ vz)))
    · exact vc (mem_union_left _ (mem_union_right _ (eq ▸ vz)))
  obtain ⟨x,xm,y,ym,xy⟩ := one_lt_card.mp (show 1<W.card by omega)
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  exact xy (unique_uncovered G sat.prop B L p lc sub pl dp (fun _ m => (mem_filter.mp m).2)
    (fun v vm => Nat.le_of_lt_succ (mem_filter.mp vm).2)
    (fun v vm => full v (mem_sdiff.mp vm).2) two x y (info x xm).1 (info y ym).1 (info x xm).2 (info y ym).2)

#print axioms seventeen_singletons_cut_85

/-- Twenty or more distinct neighbourhoods imply a cut with loss at most seventeen
in the degree-five case at size 85 and maximum degree eight. -/
theorem twenty_types_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 20≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  apply seventeen_singletons_cut_85 G sat order mass cap (by omega) p dp
  let B := S G
  let P := Bᶜ
  have two := repeated_rows G P rfl
  have cover := card_union_le (B.image (N G)) (P.image (N G))
  rw [←image_union,show B∪P=univ from union_compl _] at cover
  have upper := card_image_le (s:=B) (f:=N G)
  have all : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  change 20≤(univ.image (N G)).card at types
  change 17≤B.card
  omega

#print axioms twenty_types_cut_85

/-- At nineteen distinct rows a remaining degree-five obstruction must have sixteen
singletons and three pairs. The low vertices either span no edges and send two
incidences to repeated vertices, or span one edge and send none. -/
theorem nineteen_types_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=19) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun i => G.degree i<8
    let P := Bᶜ
    let e := (G.induce (L : Set V)).edgeFinset.card
    let incidences := ∑ x∈P,(G.neighborFinset x∩L).card
    B.card=16 ∧ P.card=6 ∧ (P.image (fun x => G.neighborFinset x)).card=3 ∧
      (∀ Y∈P.image (fun x => G.neighborFinset x),(P.filter fun x => G.neighborFinset x=Y).card=2) ∧
      (∀ x∈B\L,(G.neighborFinset x∩L).card=2) ∧
      ((e=0 ∧ incidences=2) ∨ (e=1 ∧ incidences=0)) := by
  classical
  intro B L P e incidences
  let J := P.image (N G)
  let U := B\L
  let d := fun x => (mask G L x).card
  let M := U.filter fun x => d x=1
  let A := P.filter fun x => d x=1
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=19 at types; omega
  have bound : B.card≤16 := by
    by_contra! h
    exact bad (seventeen_singletons_cut_85 G sat order mass cap ht p dp h)
  have twice := repeated_rows G P rfl
  change 2*J.card≤P.card at twice
  have cover := card_union_le (B.image (N G)) J
  have eq : B.image (N G)∪J=univ.image (N G) := by rw [show J=P.image (N G) from rfl,←image_union,show B∪P=univ from union_compl _]
  rw [eq] at cover
  change (univ.image (N G)).card=19 at types
  have upper := card_image_le (s:=B) (f:=N G)
  have total : P.card+B.card=22 := by rw [show P=Bᶜ from rfl,card_compl_add_card,order]
  have bc : B.card=16 := by omega
  have pc : P.card=6 := by omega
  have jc : J.card=3 := by omega
  have pair (Y) (ym : Y∈J) : (P.filter fun x => N G x=Y).card=2 := by
    let f := fun Y => (P.filter fun x => N G x=Y).card
    have lower := repeated_class_size G P rfl
    have rest := sum_le_sum (s:=J.erase Y) (fun y m => lower y (mem_of_mem_erase m))
    change (∑ _∈J.erase Y,2)≤∑ y∈J.erase Y,f y at rest
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ym,jc] at rest
    have sum := fiberSum G P
    change (∑ z∈J,f z)=P.card at sum
    rw [←sum_erase_add _ _ ym] at sum
    have low : 2≤f Y := lower Y ym
    change f Y=2; omega
  obtain ⟨lc,sub,pack,account⟩ := low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*M.card≤min 3 e*A.card at pack
  change 2*e+2*U.card+incidences=26+M.card at account
  have uc : U.card=12 := by rw [show U=B\L from rfl,card_sdiff_of_subset sub,bc,lc]
  have aP := card_le_card (show A⊆P from filter_subset _ _)
  have aVol : A.card ≤ incidences := by
    have h := sum_le_sum (s:=P) (fun x (_ : x∈P) => show (if d x=1 then 1 else 0)≤d x by split <;> omega)
    have sumD : (∑ x∈P,d x)=incidences := by
      dsimp only [incidences]
      exact sum_congr rfl (fun _ _ => rfl)
    rw [←sumD]
    change (P.filter (fun x => d x=1)).card≤_
    simpa only [sum_boole,Nat.cast_id] using h
  have limits : M.card=0 ∧ ((e=0 ∧ incidences=2) ∨ (e=1 ∧ incidences=0)) := by
    by_cases hz : e=0
    · rw [hz] at pack; simp only [Nat.min_zero,Nat.zero_mul] at pack; omega
    by_cases ho : e=1
    · rw [ho] at pack; norm_num at pack; omega
    by_cases ht : e=2
    · rw [ht] at pack; norm_num at pack; omega
    have up : min 3 e*A.card≤3*A.card := Nat.mul_le_mul_right _ (min_le_left _ _)
    omega
  refine ⟨bc,pc,jc,pair,?_,limits.2⟩
  intro x xm
  have unique := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have dx : G.degree x=8 := by
    have h := cap x; by_contra off
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have rr := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x dx unique bad
  change 1≤_ ∧ _≤2 ∧ _ at rr
  rw [show (N G x).filter (fun i => G.degree i<8)=mask G L x by ext i; simp [L,mask]] at rr
  have off : d x≠1 := fun one => notMem_empty x ((card_eq_zero.mp limits.1) ▸ (mem_filter.mpr ⟨xm,one⟩ : x∈M))
  change 1≤d x ∧ d x≤2 ∧ _ at rr
  change d x=2; omega

#print axioms nineteen_types_frontier_85

end Erdos23AdjacentNine.ContactBudget85
