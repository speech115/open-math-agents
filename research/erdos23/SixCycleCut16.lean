import SixCycleLows16
import SixCycleNames16

/-! Transfer the cycle's two sides to the labelled incidence certificate,
including every degree and all six pair classes. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleCut16
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair repeatedRow)
open FiveTotals16 (edgesOn)
open SixCycleQuot16 (Representatives pull pull_map)
open SixCycleNames16 (name_rows name_reps name_lows)
open SixCycleBounds16 (rows)
open private mask neighbor_independent from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private full_budget from SixEdgeCounts16
open private N from Deficit85
open private same_traces tag from NineteenPairs85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem translate (P : Finset V) (R : Representatives G P) (v : V) (vp : v∈P) :
    ∃ d∈R.vertices,∀ x,v∈N G x ↔ d∈N G x := by
  obtain ⟨d,dm,eq⟩ := R.covers v vp
  refine ⟨d,dm,fun x => ?_⟩
  have h : x∈G.neighborFinset v ↔ x∈G.neighborFinset d := eq ▸ Iff.rfl
  simpa only [N,mem_neighborFinset,G.adj_comm x v,G.adj_comm x d] using h

private theorem recover (P : Finset V) (R : Representatives G P) (x y : V)
    (eq : mask G R.vertices x=mask G R.vertices y) : mask G P x=mask G P y := by
  ext v
  by_cases vp : v∈P
  · obtain ⟨d,dm,same⟩ := translate G P R v vp
    have h : d∈mask G R.vertices x ↔ d∈mask G R.vertices y := eq ▸ Iff.rfl
    simp only [mask,mem_inter,dm,and_true] at h
    simpa only [mask,mem_inter,vp,and_true] using (same x).trans (h.trans (same y).symm)
  · simp [mask,vp]

private theorem lift_disjoint (P : Finset V) (R : Representatives G P) (x y : V)
    (ds : Disjoint (mask G R.vertices x) (mask G R.vertices y)) : Disjoint (mask G P x) (mask G P y) := by
  apply Finset.disjoint_left.mpr
  intro v vx vy
  obtain ⟨d,dm,same⟩ := translate G P R v (mem_inter.mp vx).2
  exact Finset.disjoint_left.mp ds (mem_inter.mpr ⟨(same x).mp (mem_inter.mp vx).1,dm⟩)
    (mem_inter.mpr ⟨(same y).mp (mem_inter.mp vy).1,dm⟩)

set_option maxHeartbeats 1000000 in
/-- A four-cycle among the six full singleton vertices guarantees the required cut. -/
theorem four_cycle_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (four : edgesOn G (fullRows G)=4) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let U := fullRows G
  let P := (uniques G)ᶜ
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨R⟩ := SixCycleQuot16.choose_representatives G P jc classes
  obtain ⟨base⟩ := SixCycleSides16.cycle_frame_85 G sat order mass cap types p dp bad four
  obtain ⟨F,u,v,_,iso,ua,va,vb⟩ := SixCycleLows16.orient_85 G sat order mass cap types p dp bad base R
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  change (lows G).card=4 at lc
  change lows G⊆uniques G at sub
  obtain ⟨_,two,_,spectrum⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  have massP : edgesOn G P=28 := (spectrum.resolve_left (fun h => (by omega : edgesOn G (fullRows G)≠0) h.1)).2
  have scaled := R.edges
  have core : edgesOn G R.vertices=7 := by omega
  obtain ⟨low,loCover,loA,loB,loV⟩ := name_lows F.A F.B (lowPair G v) (lows G) F.ac F.bc lc F.lows_eq inter_subset_right va vb
  obtain ⟨row,rc,x0,x1,y2,y3,r4,r5⟩ := name_rows F.X F.Y F.I U F.xc F.yc u v iso F.full uc
  have ru (i : Fin 6) : row i∈U := rc ▸ mem_map_of_mem _ (mem_univ _)
  have iu : u∈F.I := iso ▸ mem_insert_self ..
  have iv : v∈F.I := iso ▸ mem_insert_of_mem (mem_singleton_self _)
  let T := mask G R.vertices
  have xTrace {i j : Fin 6} (ne : i≠j) (loweq : lowPair G (row i)=lowPair G (row j)) : T (row i)≠T (row j) := by
    intro eq
    have er := recover G P R _ _ eq
    have same := same_traces G sat (uniques G) (lows G) lc two (fun w wm => (mem_filter.mp wm).2)
      (ru i) (ru j) loweq (congrArg (Finset.image (N G)) er)
    exact ne (row.injective same)
  have diffX := xTrace (i:=0) (j:=1) (by decide) ((F.left _ x0).trans (F.left _ x1).symm)
  have diffY := xTrace (i:=2) (j:=3) (by decide) ((F.right _ y2).trans (F.right _ y3).symm)
  have noOverlap {x y} (xm : x∈F.X) (ym : y∈F.Y) : Disjoint (T x) (T y) := by
    apply Finset.disjoint_left.mpr; intro z zx zy
    have see (a) (az : z∈T a) := ((G.mem_neighborFinset a z).mp (mem_inter.mp az).1).symm
    exact neighbor_independent G sat.prop z x y ((G.mem_neighborFinset _ _).mpr (see x zx))
      ((G.mem_neighborFinset _ _).mpr (see y zy)) (F.cross _ xm _ ym)
  have apart : Disjoint (T (row 0)∪T (row 1)) (T (row 2)∪T (row 3)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨noOverlap x0 y2,noOverlap x0 y3⟩,
      disjoint_union_right.mpr ⟨noOverlap x1 y2,noOverlap x1 y3⟩⟩
  obtain ⟨_,_,act,quiet⟩ := SixCycleSupport16.four_active_rows_85 G sat order mass cap types p dp bad four
  have tc (i j : Fin 6) (h : G.Adj (row i) (row j)) : (T (row i)).card=2 := by
    have m : row i∈U.filter (fun x => 0<(G.neighborFinset x∩U).card) := mem_filter.mpr ⟨ru i,card_pos.mpr ⟨row j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,ru j⟩⟩⟩
    have e := (act (row i) m).2
    have d : (repeatedRow G (row i)).card=2*(T (row i)).card := R.neighbours _
    change (repeatedRow G (row i)).card=4 at e; omega
  have offSize (i : Fin 6) (im : row i∈F.I) : (T (row i)).card=3 := by
    have z := F.isolated _ im
    have mm : row i∈U\(U.filter fun x => 0<(G.neighborFinset x∩U).card) := mem_sdiff.mpr ⟨ru i,fun m => (by omega : ¬0<(G.neighborFinset (row i)∩fullRows G).card) (mem_filter.mp m).2⟩
    have e := (quiet (row i) mm).2
    have d : (repeatedRow G (row i)).card=2*(T (row i)).card := R.neighbours _
    change (repeatedRow G (row i)).card=6 at e; omega
  obtain ⟨rep,dc,h0,h1,h2,h3⟩ := name_reps R.vertices _ _ _ _ R.count
    (union_subset (union_subset inter_subset_right inter_subset_right) (union_subset inter_subset_right inter_subset_right)) apart
    (tc 0 2 (F.cross _ x0 _ y2)) (tc 1 2 (F.cross _ x1 _ y2))
    (tc 2 0 (F.cross _ x0 _ y2).symm) (tc 3 0 (F.cross _ x0 _ y3).symm) diffX diffY
  let t := pull G rep (row 4)
  let s := pull G rep (row 5)
  have mapped (i) : (pull G rep (row i)).map rep=T (row i) := pull_map G rep R.vertices dc (row i)
  have tsize : t.card=3 := (card_map ..).symm.trans ((congrArg card (mapped 4)).trans (offSize 4 (r4.symm ▸ iu)))
  have ssize : s.card=3 := (card_map ..).symm.trans ((congrArg card (mapped 5)).trans (offSize 5 (r5.symm ▸ iv)))
  have trace : ∀ i,pull G rep (row i)=rows t s i := by
    intro i; fin_cases i
    · exact map_inj.mp ((mapped 0).trans h0)
    · exact map_inj.mp ((mapped 1).trans h1)
    · exact map_inj.mp ((mapped 2).trans h2)
    · exact map_inj.mp ((mapped 3).trans h3)
    · rfl
    · rfl
  have placement : ∀ i,pull G low (row i)=SixCycleBounds16.lows i := by
    intro i; apply (show (pull G low (row i)).map low=(SixCycleBounds16.lows i).map low → _ from map_inj.mp)
    have h : (pull G low (row i)).map low=lowPair G (row i) := pull_map G low _ loCover _
    rw [h]; fin_cases i
    · exact (F.left _ x0).trans loA
    · exact (F.left _ x1).trans loA
    · exact (F.right _ y2).trans loB
    · exact (F.right _ y3).trans loB
    · exact r4 ▸ ua.trans loA
    · exact r5 ▸ loV
  have comp : F.B=lows G\F.A := by
    rw [←F.lows_eq]; ext x; simp only [mem_sdiff,mem_union]
    have d : x∈F.A → x∈F.B → False := fun a b => Finset.disjoint_left.mp F.apart a b
    exact ⟨fun b => ⟨Or.inr b,fun a => d a b⟩,fun ⟨ab,na⟩ => ab.resolve_left na⟩
  have meets (i : Fin 6) (im : row i∈F.Y) : ¬Disjoint t (pull G rep (row i)) := by
    intro ds
    have d : Disjoint (t.map rep) ((pull G rep (row i)).map rep) := by
      apply Finset.disjoint_left.mpr; intro z zu zi
      obtain ⟨a,am,rfl⟩ := mem_map.mp zu
      obtain ⟨b,bm,eq⟩ := mem_map.mp zi
      exact Finset.disjoint_left.mp ds am (rep.injective eq ▸ bm)
    change Disjoint ((pull G rep (row 4)).map rep) _ at d
    rw [mapped,mapped] at d
    have adj := (FiveSectors16.adjacent_iff G sat lc two _ _ (ru 4) (ru i)).mpr
      ⟨by rw [r4,ua,F.right _ im,comp],lift_disjoint G P R _ _ d⟩
    have m : (G.neighborFinset (row 4)∩U).Nonempty := ⟨row i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,ru i⟩⟩
    have z := F.isolated u iu
    rw [←r4] at z
    change (G.neighborFinset (row 4)∩U).card=0 at z
    exact (Nat.ne_of_gt (card_pos.mpr m)) z
  apply SixCycleQuot16.exclude_indexed_cycle G sat.prop cap sub R core row rep low rc dc loCover t s tsize ssize trace placement
  · have h := meets 2 y2
    rw [trace] at h
    simpa [rows] using h
  · have h := meets 3 y3
    rw [trace] at h
    simpa [rows] using h

#print axioms four_cycle_cut_85

/-- The sole remaining profile has independent full singletons. Each sees
two lows and six repeated vertices, and the repeated vertices span 24 edges. -/
theorem only_edgeless_singletons_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    edgesOn G (fullRows G)=0 ∧ edgesOn G (uniques G)ᶜ=24 ∧ edgesOn G (lows G)=1 ∧
      ∀ x∈fullRows G,(mask G (lows G) x).card=2 ∧ (mask G (fullRows G) x).card=0 ∧
        (mask G (uniques G)ᶜ x).card=6 := by
  classical
  obtain ⟨_,two,one,choices⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  obtain ⟨zero,paired⟩ := choices.resolve_right (fun h => bad (four_cycle_cut_85 G sat order mass cap types p dp h.1))
  obtain ⟨jc,_,_,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨R⟩ := SixCycleQuot16.choose_representatives G (uniques G)ᶜ jc classes
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  have vol : (∑ x∈fullRows G,(mask G (fullRows G) x).card)=2*edgesOn G (fullRows G) :=
    FiveHighParts.induced_volume G _
  rw [zero] at vol
  refine ⟨zero,paired,one,?_⟩
  intro x xm
  have bound := single_le_sum (f:=fun v => (mask G (fullRows G) v).card) (fun _ _ => Nat.zero_le _) xm
  have z : (mask G (fullRows G) x).card=0 := by omega
  have lo : (mask G (lows G) x).card=2 := two x xm
  have deg := full_budget G cap sub R.vertices R.neighbours x xm
  rw [lo,z] at deg
  refine ⟨lo,z,?_⟩
  change (G.neighborFinset x∩(uniques G)ᶜ).card=6
  rw [R.neighbours]
  change 2+0+2*(G.neighborFinset x∩R.vertices).card=8 at deg
  omega

#print axioms only_edgeless_singletons_85
end Erdos23AdjacentNine.SixCycleCut16
