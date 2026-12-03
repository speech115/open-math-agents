import Unique86

/-! Eight-point overlaps of degree-nine neighbourhoods in the maximal 86-edge stratum. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Partners86
open private neighbor_independent from AdjacentNine
open private TripleClass86.distinct_bound from TripleClass86
open private CloseRows86.not_seven from CloseRows86
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.ns Repeated86.lows Repeated86.deg from Repeated86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev N (v : V) := G.neighborFinset v
private noncomputable abbrev A := univ.filter fun i => G.degree i=9
private noncomputable abbrev C (v : V) := (A G).filter fun j => N G j=N G v
private noncomputable abbrev m (a b : V) := (N G a∩N G b).card
private noncomputable abbrev row (T : Finset V) (i : V) := (N G i∩T).card

/-- A common degree-eight neighbour with at most three high neighbours forces
two different high rows to differ by a single exchange. -/
theorem shared_low_eight (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) (i j k : V)
    (di : G.degree i=9) (dj : G.degree j=9) (dk : G.degree k=8)
    (diff : G.neighborFinset i≠G.neighborFinset j) (ki : k∈G.neighborFinset i) (kj : k∈G.neighborFinset j)
    (few : (G.neighborFinset k∩(univ.filter fun x => G.degree x=9)).card≤3) :
    (G.neighborFinset i∩G.neighborFinset j).card=8 := by
  let o : Repeated86.Obs G := Repeated86.Obs.mk ht order mass cap six bad
  let L := N G k\A G
  let Z := N G i∪N G j
  have sum := card_sdiff_add_card_inter (N G k) (A G)
  rw [G.card_neighborFinset_eq_degree,dk] at sum
  change L.card+row G (A G) k=8 at sum
  change row G (A G) k≤3 at few
  have indep (v) (kv : k∈N G v) : Disjoint (N G v) L :=
    disjoint_left.mpr fun y yv yl => neighbor_independent G ht v k y kv yv ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yl).1)
  have dis : Disjoint Z L := disjoint_union_left.mpr ⟨indep i ki,indep j kj⟩
  have low : Z∪L⊆(A G)ᶜ := union_subset (union_subset (Repeated86.lows G o di) (Repeated86.lows G o dj))
    (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
  have maxZ := card_le_card low
  rw [card_union_of_disjoint dis,card_compl,order,show (A G).card=6 from six] at maxZ
  have both := card_union_add_card_inter (N G i) (N G j)
  rw [Repeated86.ns G di,Repeated86.ns G dj] at both
  change Z.card+m G i j=9+9 at both
  have cap8 := TripleClass86.distinct_bound G dj di diff
  change m G i j≤8 at cap8
  have no7 := CloseRows86.not_seven G ht order mass cap six bad j i dj di
  change m G i j≠7 at no7; change m G i j=8
  clear * - cap8 no7 maxZ sum few both; omega

/-- For an eight-overlap pair, every other neighbourhood has at most six
points in either root and three or four points outside their union. -/
theorem eight_partner_bound (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) (a b j : V)
    (da : G.degree a=9) (db : G.degree b=9) (dj : G.degree j=9) (ab : (G.neighborFinset a∩G.neighborFinset b).card=8)
    (ja : G.neighborFinset j≠G.neighborFinset a) (jb : G.neighborFinset j≠G.neighborFinset b) :
    let W := G.neighborFinset a∪G.neighborFinset b
    let K := (univ.filter (fun i => G.degree i=9))ᶜ\W
    ((G.neighborFinset j∩K).card=3 ∨ (G.neighborFinset j∩K).card=4) ∧ (G.neighborFinset j∩W).card≤6 := by
  intro W K
  have h := CloseRows86.residual_high_rows G ht order mass cap six bad a b da db (.inr ab) j (mem_filter.mpr ⟨mem_univ _,dj⟩)
  have nz := mt h.2.2.1.mp (not_or.mpr ⟨ja,jb⟩)
  have opts := (h.2.2.2.2 ab).resolve_left nz
  refine ⟨opts,?_⟩
  have sum := h.1
  change row G W j+row G K j=9 at sum
  change row G K j=3 ∨ row G K j=4 at opts
  change row G W j≤6; omega

/-- Each endpoint of an eight-overlap is the only high vertex having its
neighbourhood. -/
theorem eight_pair_singletons (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) (a b : V)
    (da : G.degree a=9) (db : G.degree b=9) (ab : (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let H := univ.filter fun i => G.degree i=9
    H.filter (fun i => G.neighborFinset i=G.neighborFinset a)={a} ∧
    H.filter (fun i => G.neighborFinset i=G.neighborFinset b)={b} := by
  classical
  intro H
  obtain ⟨six,five⟩ := Unique86.five_high_types G sat order mass cap bad
  let W := N G a∪N G b
  let K := Hᶜ\W
  let F := C G a∪C G b
  let B := H\F
  have diff : N G a≠N G b := by
    intro e; change (N G a∩N G b).card=8 at ab; rw [e,inter_self,Repeated86.ns G db] at ab; omega
  have sep : Disjoint (C G a) (C G b) := disjoint_left.mpr fun _ h t => diff ((mem_filter.mp h).2.symm.trans (mem_filter.mp t).2)
  have ha : a∈C G a := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,da⟩,rfl⟩
  have hb : b∈C G b := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,db⟩,rfl⟩
  have ca := card_pos.mpr (show (C G a).Nonempty from ⟨a,ha⟩)
  have cb := card_pos.mpr (show (C G b).Nonempty from ⟨b,hb⟩)
  have span := card_sdiff_of_subset (show F⊆H from union_subset (filter_subset _ _) (filter_subset _ _))
  change B.card=H.card-F.card at span
  have fsz : F.card=(C G a).card+(C G b).card := card_union_of_disjoint sep
  have sixH : H.card=6 := six
  suffices 4≤B.card by
    have single (v : V) (hv : v∈C G v) (one : (C G v).card=1) : C G v={v} := by
      apply Eq.symm; apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
      rw [one,card_singleton]
    exact ⟨single a ha (by omega),single b hb (by omega)⟩
  by_contra! few
  have desc (i) (hi : i∈B) : G.degree i=9 ∧ N G i≠N G a ∧ N G i≠N G b := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hi
    exact ⟨(mem_filter.mp h).2,fun eq => no (mem_union_left _ (mem_filter.mpr ⟨h,eq⟩)),
      fun eq => no (mem_union_right _ (mem_filter.mpr ⟨h,eq⟩))⟩
  have cover : H.image (N G)⊆insert (N G a) (insert (N G b) (B.image (N G))) := by
    intro n h; obtain ⟨i,ih,rfl⟩ := mem_image.mp h
    by_cases c : i∈F
    · exact (mem_union.mp c).elim (fun h => mem_insert.mpr (.inl (mem_filter.mp h).2))
        (fun h => mem_insert_of_mem (mem_insert.mpr (.inl (mem_filter.mp h).2)))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨ih,c⟩)))
  have lo := card_le_card cover
  have ua := card_insert_le (N G a) (insert (N G b) (B.image (N G)))
  have ub := card_insert_le (N G b) (B.image (N G))
  change 5≤(H.image (N G)).card at five
  have pool : 3≤(B.image (N G)).card := by omega
  have bounds := SixBlocks86.residual_counts G sat.prop order mass cap six bad a b da db (.inr ab)
  have sz := bounds.1; change K.card+2=(N G a∩N G b).card at sz
  have ks : K.card=6 := by rw [show (N G a∩N G b).card=8 from ab] at sz; omega
  have floor := bounds.2.2.1; change 4*K.card≤14+(∑ i∈H,row G K i) at floor
  have off (i) (ih : i∈H) (ib : i∉B) : row G K i=0 := by
    have cl : i∈F := by by_contra no; exact ib (mem_sdiff.mpr ⟨ih,no⟩)
    have sub : N G i⊆W := (mem_union.mp cl).elim
      (fun h => (mem_filter.mp h).2 ▸ subset_union_left) (fun h => (mem_filter.mp h).2 ▸ subset_union_right)
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => (mem_sdiff.mp (mem_inter.mp hj).2).2 (sub (mem_inter.mp hj).1))
  rw [←sum_subset (show B⊆H from sdiff_subset) off] at floor
  have options (i) (hi : i∈B) : row G K i=3 ∨ row G K i=4 :=
    (eight_partner_bound G sat.prop order mass cap six bad a b i da db (desc i hi).1 ab (desc i hi).2.1 (desc i hi).2.2).1
  obtain ⟨i,hi,i4⟩ : ∃ i∈B,row G K i=4 := by
    by_contra! no
    have u := sum_le_sum (s:=B) (fun i h => (options i h).resolve_right (no i h) |>.le)
    rw [sum_const,Nat.nsmul_eq_mul] at u; omega
  obtain ⟨j,hj,l,hl,jl⟩ := one_lt_card.mp (show 1<((B.image (N G)).erase (N G i)).card by rw [card_erase_of_mem (mem_image_of_mem _ hi)]; omega)
  obtain ⟨ji,jin⟩ := mem_erase.mp hj
  obtain ⟨li,lin⟩ := mem_erase.mp hl
  obtain ⟨v,hv,rfl⟩ := mem_image.mp jin
  obtain ⟨w,hw,rfl⟩ := mem_image.mp lin
  have force (y) (hy : y∈B) (dif : N G y≠N G i) : m G i y=8 := by
    let I := N G i∩K
    let Y := N G y∩K
    have large : 3≤Y.card := by have p := options y hy; change Y.card=3 ∨ Y.card=4 at p; omega
    have e := card_union_add_card_inter I Y
    have u := card_le_card (show I∪Y⊆K from union_subset inter_subset_right inter_subset_right)
    obtain ⟨k,h⟩ := card_pos.mp (show 0<(I∩Y).card by change I.card=4 at i4; omega)
    obtain ⟨ki,kk⟩ := mem_inter.mp (mem_inter.mp h).1
    have ky := (mem_inter.mp (mem_inter.mp h).2).1
    have sub : N G k∩H⊆B := by
      intro t ht; have kt := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm
      refine mem_sdiff.mpr ⟨(mem_inter.mp ht).2,fun root => ?_⟩
      exact (mem_union.mp root).elim (fun z => (mem_sdiff.mp kk).2 (mem_union_left _ ((mem_filter.mp z).2 ▸ kt)))
        (fun z => (mem_sdiff.mp kk).2 (mem_union_right _ ((mem_filter.mp z).2 ▸ kt)))
    exact shared_low_eight G sat.prop order mass cap six bad i y k (desc i hi).1 (desc y hy).1 ((bounds.2.2.2.1 k kk).1)
      dif.symm ki ky ((card_le_card sub).trans (by omega))
  have iv := force v hv ji
  have iw := force w hw li
  have unionBound := (eight_partner_bound G sat.prop order mass cap six bad i v w (desc i hi).1 (desc v hv).1
    (desc w hw).1 iv li jl.symm).2
  have sub : N G w∩N G i⊆N G w∩(N G i∪N G v) := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,mem_union_left _ (mem_inter.mp h).2⟩
  have u := (card_le_card sub).trans unionBound
  rw [inter_comm (N G w) (N G i)] at u
  change m G i w≤6 at u; omega

/- Any three outsiders contain an equal pair or an eight-overlap. If two
different rows with smaller overlap share a residual vertex, their union
must cover the entire residual block. A common residual neighbour cannot
miss a third outsider, since it would then have at most three high neighbours. -/
private theorem outsider_edge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (A G).card=6) (bad : ¬∃ color : V → Bool,lossOn G univ color≤34)
    {a b : V} (da : G.degree a=9) (db : G.degree b=9) (ab : m G a b=8)
    (E : Finset V) (sub : E⊆A G\{a,b}) (three : E.card=3) :
    ∃ i∈E,∃ j∈E,i≠j ∧ 8≤m G i j := by
  classical
  by_contra none
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let W := N G a∪N G b
  let K := (A G)ᶜ\W
  let R (i : V) := N G i∩K
  have deg (i) (h : i∈E) := Repeated86.deg G (mem_sdiff.mp (sub h)).1
  have ab' : a≠b := by intro h; subst b; change (N G a∩N G a).card=8 at ab; rw [inter_self,Repeated86.ns G da] at ab; omega
  have singles := eight_pair_singletons G sat order mass cap bad a b da db ab
  have sizes (i) (hi : i∈E) : 3≤(R i).card ∧ (R i).card≤4 := by
    obtain ⟨ih,away⟩ := mem_sdiff.mp (sub hi)
    have miss (v : V) (eq : C G v={v}) (nv : i≠v) : N G i≠N G v := by
      intro e
      exact nv (mem_singleton.mp (eq.le (mem_filter.mpr ⟨ih,e⟩)))
    have u := (eight_partner_bound G sat.prop order mass cap six bad a b i da db (deg i hi) ab
      (miss a singles.1 (fun e => away (mem_insert.mpr (.inl e))))
      (miss b singles.2 (fun e => away (mem_insert_of_mem (mem_singleton.mpr e))))).1
    change (R i).card=3 ∨ (R i).card=4 at u; omega
  have far (i j) (hi : i∈E) (hj : j∈E) (ne : i≠j) : m G i j≤6 := by
    have h : ¬8≤m G i j := fun m => none ⟨i,hi,j,hj,ne,m⟩
    have n : m G i j≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad j i (deg j hj) (deg i hi)
    omega
  have different (i j) (hi : i∈E) (hj : j∈E) (ne : i≠j) : N G i≠N G j := by
    intro eq; have h := far i j hi hj ne
    change (N G i∩N G j).card≤6 at h; rw [eq,inter_self,Repeated86.ns G (deg j hj)] at h; omega
  have bounds := SixBlocks86.residual_counts G sat.prop order mass cap six bad a b da db (.inr ab)
  have ks := bounds.1; change K.card+2=m G a b at ks
  have k6 : K.card=6 := by omega
  have allOrNone (i j) (hi : i∈E) (hj : j∈E) (ne : i≠j) (k) (ki : k∈R i) (kj : k∈R j) :
      ∀ l∈E,k∈R l := by
    intro l hl
    obtain ⟨kn,kk⟩ := mem_inter.mp ki
    refine mem_inter.mpr ⟨?_,kk⟩
    by_contra miss
    have same (v) (edge : v∈N G k) : k∈N G v := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp edge).symm
    let O : Finset V := {a,b,l}
    have al : a≠l := fun e => (mem_sdiff.mp (sub hl)).2 (mem_insert.mpr (.inl e.symm))
    have bl : b≠l := fun e => (mem_sdiff.mp (sub hl)).2 (mem_insert_of_mem (mem_singleton.mpr e.symm))
    have oc : O.card=3 := by simp [O,ab',al,bl]
    have oh : O⊆A G := by
      intro v h; simp only [O,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,da⟩
      · exact mem_filter.mpr ⟨mem_univ _,db⟩
      · exact (mem_sdiff.mp (sub hl)).1
    have inc : N G k∩A G⊆A G\O := by
      intro v h; refine mem_sdiff.mpr ⟨(mem_inter.mp h).2,?_⟩
      have kv := same v (mem_inter.mp h).1
      intro vo; simp only [O,mem_insert,mem_singleton] at vo
      rcases vo with rfl|rfl|rfl
      · exact (mem_sdiff.mp kk).2 (mem_union_left _ kv)
      · exact (mem_sdiff.mp kk).2 (mem_union_right _ kv)
      · exact miss kv
    have small := card_le_card inc
    rw [card_sdiff_of_subset oh,six,oc] at small
    have eight := shared_low_eight G sat.prop order mass cap six bad i j k (deg i hi) (deg j hj)
      (bounds.2.2.2.1 k kk).1 (different i j hi hj ne) kn (mem_inter.mp kj).1 small
    exact none ⟨i,hi,j,hj,ne,eight.ge⟩
  have cover (i j) (hi : i∈E) (hj : j∈E) (ne : i≠j) (hit : (R i∩R j).Nonempty) : K⊆R i∪R j := by
    obtain ⟨k,hk⟩ := hit
    obtain ⟨ki,kk⟩ := mem_inter.mp (mem_inter.mp hk).1
    have kj := (mem_inter.mp (mem_inter.mp hk).2).1
    let U := N G i∪N G j
    let Y := N G k∩W
    have y4 : 4≤Y.card := (bounds.2.2.2.1 k kk).2
    have dis (v) (kv : k∈N G v) : Disjoint (N G v) Y := disjoint_left.mpr fun t tv ty =>
      neighbor_independent G sat.prop v k t kv tv ((G.mem_neighborFinset _ _).mp (mem_inter.mp ty).1)
    have dj : Disjoint U Y := disjoint_union_left.mpr ⟨dis i ki,dis j kj⟩
    have wl : W⊆(A G)ᶜ := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
    have ul : U⊆(A G)ᶜ := union_subset (Repeated86.lows G o (deg i hi)) (Repeated86.lows G o (deg j hj))
    have sum := card_union_add_card_inter (N G i) (N G j)
    rw [Repeated86.ns G (deg i hi),Repeated86.ns G (deg j hj)] at sum
    change U.card+m G i j=9+9 at sum
    have lim := far i j hi hj ne
    have eq : U∪Y=(A G)ᶜ := eq_of_subset_of_card_le (union_subset ul (Subset.trans inter_subset_right wl)) (by
      rw [card_compl,order,six,card_union_of_disjoint dj]; omega)
    intro z zk
    have u := (mem_union.mp (eq.ge (mem_sdiff.mp zk).1)).resolve_right (fun y => (mem_sdiff.mp zk).2 (mem_inter.mp y).2)
    exact (mem_union.mp u).elim (fun n => mem_union_left _ (mem_inter.mpr ⟨n,zk⟩))
      (fun n => mem_union_right _ (mem_inter.mpr ⟨n,zk⟩))
  obtain ⟨x,y,z,xy,xz,yz,set⟩ := card_eq_three.mp three
  have hx : x∈E := set ▸ by simp
  have hy : y∈E := set ▸ by simp
  have hz : z∈E := set ▸ by simp
  have intersect : ∃ i∈E,∃ j∈E,i≠j ∧ (R i∩R j).Nonempty := by
    by_contra no
    have sep (i j) (hi : i∈E) (hj : j∈E) (ne : i≠j) : Disjoint (R i) (R j) := disjoint_left.mpr fun v vi vj =>
      no ⟨i,hi,j,hj,ne,v,mem_inter.mpr ⟨vi,vj⟩⟩
    have u := card_le_card (show (R x∪R y)∪R z⊆K from union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep x z hx hz xz,sep y z hy hz yz⟩),
      card_union_of_disjoint (sep x y hx hy xy),k6] at u
    have h := (sizes x hx).1; have j := (sizes y hy).1; have l := (sizes z hz).1; omega
  obtain ⟨i,hi,j,hj,ij,k,hk⟩ := intersect
  have common := allOrNone i j hi hj ij k (mem_inter.mp hk).1 (mem_inter.mp hk).2
  have cov (u v) (hu : u∈E) (hv : v∈E) (uv : u≠v) := cover u v hu hv uv ⟨k,mem_inter.mpr ⟨common u hu,common v hv⟩⟩
  have whole : K⊆R x := by
    intro t ht; by_contra no
    have ty := (mem_union.mp (cov x y hx hy xy ht)).resolve_left no
    have tz := (mem_union.mp (cov x z hx hz xz ht)).resolve_left no
    exact no (allOrNone y z hy hz yz t ty tz x hx)
  have size := card_le_card whole; have top := (sizes x hx).2; omega

private abbrev Mate (i j : V) := i≠j ∧ 8≤m G i j
private theorem reverse {i j : V} (h : Mate G i j) : Mate G j i := by
  refine ⟨h.1.symm,?_⟩; simpa only [m,inter_comm] using h.2

private theorem unique_partner (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) {i j k : V} (hi : i∈A G) (hj : j∈A G) (hk : k∈A G)
    (ij : Mate G i j) (ik : Mate G i k) : j=k := by
  by_contra jk
  obtain ⟨six,_,small⟩ := TripleClass86.twin_classes_at_most_two G sat order mass cap bad
  have di := Repeated86.deg G hi
  have close (u v) (hu : u∈A G) (hv : v∈A G) (iu : Mate G i u) (iv : Mate G i v)
      (uv : u≠v) (dif : N G i≠N G u) : False := by
    have du := Repeated86.deg G hu
    have dv := Repeated86.deg G hv
    have e : m G i u=8 := le_antisymm (TripleClass86.distinct_bound G du di dif) iu.2
    have s := eight_pair_singletons G sat order mass cap bad i u di du e
    have exclude (t : V) (single : C G t={t}) (ne : t≠v) : N G v≠N G t :=
      fun eq => ne (mem_singleton.mp (single.le (mem_filter.mpr ⟨hv,eq⟩))).symm
    have lim := (eight_partner_bound G sat.prop order mass cap six bad i u v di du dv e (exclude i s.1 iv.1) (exclude u s.2 uv)).2
    have sub : N G i∩N G v⊆N G v∩(N G i∪N G u) :=
      fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).2,mem_union_left _ (mem_inter.mp h).1⟩
    have top : m G i v≤6 := (card_le_card sub).trans lim
    have lo := iv.2; omega
  by_cases jrow : N G i=N G j
  · by_cases krow : N G i=N G k
    · have sub : ({i,j,k} : Finset V)⊆C G i := by
        intro v h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl
        · exact mem_filter.mpr ⟨hi,rfl⟩
        · exact mem_filter.mpr ⟨hj,jrow.symm⟩
        · exact mem_filter.mpr ⟨hk,krow.symm⟩
      have lim := (card_le_card sub).trans (small i hi)
      simp [ij.1,ik.1,jk] at lim
    · exact close k j hk hj ik ij (Ne.symm jk) krow
  · exact close j k hj hk ij ik jk jrow

/-- In a maximal obstruction the six degree-nine vertices form three pairs.
Inside each pair the two neighbourhoods have at least eight common vertices;
a vertex has no second partner. -/
theorem high_partner_matching (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let H := univ.filter fun i => G.degree i=9
    H.card=6 ∧ ∀ i∈H,∃! j,j∈H ∧ i≠j ∧ 8≤(G.neighborFinset i∩G.neighborFinset j).card := by
  classical
  intro H
  have six := (Unique86.five_high_types G sat order mass cap bad).1
  obtain ⟨a,b,da,db,ab⟩ := Unique86.eight_overlap_necessary G sat order mass cap bad
  have ne : a≠b := by intro e; subst b; rw [inter_self,G.card_neighborFinset_eq_degree,da] at ab; omega
  have ha : a∈H := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈H := mem_filter.mpr ⟨mem_univ _,db⟩
  have link : Mate G a b := ⟨ne,ab.ge⟩
  refine ⟨six,?_⟩
  intro i hi
  suffices ex : ∃ j,j∈H ∧ Mate G i j by
    obtain ⟨j,hj,ij⟩ := ex
    exact ⟨j,⟨hj,ij⟩,fun k h => unique_partner G sat order mass cap bad hi h.1 hj h.2 ij⟩
  by_contra no
  have miss (j) (hj : j∈H) : ¬Mate G i j := fun h => no ⟨j,hj,h⟩
  have ai : a≠i := fun e => miss b hb (e ▸ link)
  have bi : b≠i := fun e => miss a ha (e ▸ reverse G link)
  let B := H\{a,b}
  have sub : ({a,b} : Finset V)⊆H := insert_subset ha (singleton_subset_iff.mpr hb)
  have b4 : B.card=4 := by dsimp only [B]; rw [card_sdiff_of_subset sub,card_pair ne,show H.card=6 from six]
  have ib : i∈B := mem_sdiff.mpr ⟨hi,by simp [ai.symm,bi.symm]⟩
  let D := B.erase i
  have d3 : D.card=3 := by dsimp only [D]; rw [card_erase_of_mem ib,b4]
  have edge (v w : V) (hv : v∈D) (hw : w∈D) (vw : v≠w) : Mate G v w := by
    let T : Finset V := {i,v,w}
    obtain ⟨vi,vb⟩ := mem_erase.mp hv
    obtain ⟨wi,wb⟩ := mem_erase.mp hw
    have tt : T.card=3 := by simp [T,vi.symm,wi.symm,vw]
    have tb : T⊆B := insert_subset ib (insert_subset vb (singleton_subset_iff.mpr wb))
    obtain ⟨u,hu,t,ht,ut,top⟩ := outsider_edge G sat order mass cap six bad da db ab T tb tt
    have uv : Mate G u t := ⟨ut,top⟩
    have un : u≠i := fun eq => miss t (mem_sdiff.mp (tb ht)).1 (eq ▸ uv)
    have tn : t≠i := fun eq => miss u (mem_sdiff.mp (tb hu)).1 (eq ▸ reverse G uv)
    simp only [T,mem_insert,mem_singleton] at hu ht
    rcases hu.resolve_left un with rfl|rfl <;> rcases ht.resolve_left tn with rfl|rfl
    · exact False.elim (ut rfl)
    · exact uv
    · exact reverse G uv
    · exact False.elim (ut rfl)
  obtain ⟨x,y,z,xy,xz,yz,set⟩ := card_eq_three.mp d3
  have hx : x∈D := set ▸ by simp
  have hy : y∈D := set ▸ by simp
  have hz : z∈D := set ▸ by simp
  have deg (v) (h : v∈D) : v∈H := (mem_sdiff.mp (mem_erase.mp h).2).1
  exact yz (unique_partner G sat order mass cap bad (deg x hx) (deg y hy) (deg z hz) (edge x y hx hy xy) (edge x z hx hz xz))

/-- A degree-eight vertex cannot have exactly three degree-nine neighbours. -/
theorem no_three_high_neighbours (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) (k : V) (dk : G.degree k=8) :
    (G.neighborFinset k∩(univ.filter fun i => G.degree i=9)).card≠3 := by
  intro three
  have six := (Unique86.five_high_types G sat order mass cap bad).1
  let T := N G k∩A G
  obtain ⟨x,y,z,xy,xz,yz,set⟩ := card_eq_three.mp three
  change T={x,y,z} at set
  have hx : x∈T := set ▸ by simp
  have hy : y∈T := set ▸ by simp
  have hz : z∈T := set ▸ by simp
  have pair (i j) (hi : i∈T) (hj : j∈T) (ne : i≠j) : Mate G i j := by
    have di := Repeated86.deg G (mem_inter.mp hi).2
    have dj := Repeated86.deg G (mem_inter.mp hj).2
    refine ⟨ne,?_⟩
    by_cases eq : N G i=N G j
    · change 8≤(N G i∩N G j).card; rw [eq,inter_self,Repeated86.ns G dj]; decide
    · have ki (v) (h : v∈T) := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
      exact (shared_low_eight G sat.prop order mass cap six bad i j k di dj dk eq (ki i hi) (ki j hj) three.le).ge
  exact yz (unique_partner G sat order mass cap bad (mem_inter.mp hx).2 (mem_inter.mp hy).2 (mem_inter.mp hz).2
    (pair x y hx hy xy) (pair x z hx hz xz))

#print axioms shared_low_eight
#print axioms eight_partner_bound
#print axioms eight_pair_singletons
#print axioms high_partner_matching
#print axioms no_three_high_neighbours
end Erdos23AdjacentNine.Partners86
