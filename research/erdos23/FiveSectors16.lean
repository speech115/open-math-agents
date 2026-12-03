import FiveLowModel16

/-! Blocks determined by complementary pairs among the four low vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveSectors16
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair repeatedRow)
open FiveBlock16 FiveLowModel16
open private complementary same_traces from NineteenPairs85
open private common_of_nonedge from ThreeSevens85
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Saturation makes disjoint repeated traces sufficient for adjacency
across complementary low pairs whenever every full singleton meets two lows. -/
theorem adjacent_iff (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(lowPair G x).card=2)
    (x y : V) (xu : x∈fullRows G) (yu : y∈fullRows G) :
    G.Adj x y ↔ lowPair G y=lows G\lowPair G x ∧ Disjoint (repeatedRow G x) (repeatedRow G y) := by
  constructor
  · intro xy
    refine ⟨complementary G sat.prop (lows G) lc xy (two x xu) (two y yu),disjoint_left.mpr ?_⟩
    intro w wx wy
    exact neighbor_independent G sat.prop x y w ((G.mem_neighborFinset _ _).mpr xy)
      (mem_inter.mp wx).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp wy).1)
  · rintro ⟨op,dis⟩
    have sep : Disjoint (lowPair G x) (lowPair G y) := op ▸ disjoint_sdiff
    obtain ⟨i,ix⟩ := card_pos.mp (show 0<(lowPair G x).card by rw [two x xu]; decide)
    have ne : x≠y := by rintro rfl; exact disjoint_left.mp sep ix ix
    by_contra non
    obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat ne non
    have wx := (G.mem_neighborFinset _ _).mpr xw
    have wy := (G.mem_neighborFinset _ _).mpr yw
    by_cases wl : w∈lows G
    · exact disjoint_left.mp sep (mem_inter.mpr ⟨wx,wl⟩) (mem_inter.mpr ⟨wy,wl⟩)
    by_cases wr : w∈(uniques G)ᶜ
    · exact disjoint_left.mp dis (mem_inter.mpr ⟨wx,wr⟩) (mem_inter.mpr ⟨wy,wr⟩)
    have wu : w∈fullRows G := mem_sdiff.mpr ⟨notMem_compl.mp wr,wl⟩
    have eq : lowPair G w=lowPair G y :=
      (complementary G sat.prop (lows G) lc xw (two x xu) (two w wu)).trans op.symm
    obtain ⟨l,lw⟩ := card_pos.mp (show 0<(lowPair G w).card by rw [two w wu]; decide)
    have ly : l∈lowPair G y := eq ▸ lw
    exact neighbor_independent G sat.prop y w l wy (mem_inter.mp ly).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp lw).1)

private theorem inject_side (M : Labels G) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(lowPair G x).card=2) (R : Finset V) :
    Set.InjOn (trace G M) (sector G R) := by
  intro x xm y ym eq
  obtain ⟨xu,rx,_⟩ := mem_filter.mp xm
  obtain ⟨yu,ry,_⟩ := mem_filter.mp ym
  exact same_traces G sat (uniques G) (lows G) lc two (fun v hv => (mem_filter.mp hv).2)
    xu yu (rx.trans ry.symm) (congrArg (Finset.image (N G)) (recover G M eq))

private theorem exact_sector (M : Labels G) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (cap : ∀ x,G.degree x≤8) (lc : (lows G).card=4) (sub : lows G⊆uniques G)
    (two : ∀ x∈fullRows G,(lowPair G x).card=2) (R : Finset V) :
    exactSide ((sector G R).image (trace G M)) ((sector G (lows G\R)).image (trace G M)) := by
  classical
  intro t tm
  obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
  obtain ⟨xu,rx,pos⟩ := mem_filter.mp xm
  have deg := full_degree G M cap sub two x xu
  let S := sector G (lows G\R)
  have eq : S.filter (fun v => Disjoint (trace G M x) (trace G M v))=G.neighborFinset x∩fullRows G := by
    ext v; constructor
    · intro vm; obtain ⟨vs,dis⟩ := mem_filter.mp vm
      obtain ⟨vu,rv,_⟩ := mem_filter.mp vs
      have adj := (adjacent_iff G sat lc two x v xu vu).2 ⟨by rw [rx]; exact rv,(separate G M x v).1 dis⟩
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,vu⟩
    · intro vm; obtain ⟨vx,vu⟩ := mem_inter.mp vm
      have adj := (G.mem_neighborFinset _ _).mp vx
      obtain ⟨pair,ds⟩ := (adjacent_iff G sat lc two x v xu vu).1 adj
      have vp : 0 < inside G v := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,xu⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨vu,by rwa [rx] at pair,vp⟩,(separate G M x v).2 ds⟩
  refine ⟨by omega,?_⟩
  change 6-weight (trace G M x)=(((S.image (trace G M)).filter _).card)
  rw [filter_image,card_image_of_injOn ((inject_side G M sat lc two _).mono (filter_subset _ _)),eq]
  change 6-weight (trace G M x)=inside G x; omega

private theorem balanced (X Y : Side) (ax : exactSide X Y) (ay : exactSide Y X) : sideEdges X=sideEdges Y := by
  have count (S T : Side) (d : exactSide S T) : sideEdges S=∑ t∈S,∑ u∈T,if Disjoint t u then 1 else 0 := by
    apply sum_congr rfl; intro t tm; rw [sum_boole]; exact (d t tm).2
  rw [count X Y ax,count Y X ay,sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  by_cases h : Disjoint x y
  · simp [h,h.symm]
  · simp [h,show ¬Disjoint y x from fun m => h m.symm]

noncomputable abbrev blockEdges (R : Finset V) := ∑ x∈sector G R,inside G x

/-- For either orientation of a low pair, give the sizes of its two active
sectors and the exact allowed number of edges running between them. -/
theorem low_pair_shapes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (R : Finset V) (rm : R∈(lows G).powersetCard 2) :
    let u := (sector G R).card
    let v := (sector G (lows G\R)).card
    shape (min u v) (max u v) (blockEdges G R) ∧ blockEdges G R=blockEdges G (lows G\R) := by
  classical
  intro u v
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨M⟩ := five_labels_85 G sat.prop order mass cap types jc bad
  let T := lows G\R
  let X := (sector G R).image (trace G M)
  let Y := (sector G T).image (trace G M)
  have flip : lows G\T=R := Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp rm).1
  have reverse := exact_sector G M sat cap lc sub two T
  rw [flip] at reverse
  have forward := exact_sector G M sat cap lc sub two R
  have count (S : Finset V) : ((sector G S).image (trace G M)).card=(sector G S).card :=
    card_image_of_injOn (inject_side G M sat lc two S)
  have cu : X.card=u := count R
  have cv : Y.card=v := count T
  have num (S : Finset V) : sideEdges ((sector G S).image (trace G M))=blockEdges G S := by
    unfold sideEdges; rw [sum_image (inject_side G M sat lc two _)]
    apply sum_congr rfl; intro x xm
    have deg := full_degree G M cap sub two x (mem_filter.mp xm).1
    unfold demand; omega
  have edge := balanced X Y forward reverse
  change sideEdges ((sector G R).image _)=sideEdges ((sector G T).image _) at edge
  rw [num,num] at edge
  obtain ⟨i,im⟩ := card_pos.mp (show 0<R.card by rw [(mem_powersetCard.mp rm).2]; decide)
  have ne : R≠T := fun eq => (mem_sdiff.mp (eq ▸ im : i∈T)).2 im
  have dis : Disjoint (sector G R) (sector G T) := Finset.disjoint_left.mpr (fun x xr xt =>
    ne ((mem_filter.mp xr).2.1.symm.trans (mem_filter.mp xt).2.1))
  have room := card_le_card (union_subset (filter_subset _ _ : sector G R⊆fullRows G)
    (filter_subset _ _ : sector G T⊆fullRows G))
  change ((sector G R)∪(sector G T)).card≤(fullRows G).card at room
  rw [card_union_of_disjoint dis,uc] at room
  refine ⟨?_,edge⟩
  by_cases le : u≤v
  · rw [min_eq_left le,max_eq_right le,←cu,←cv,←num]
    exact oriented_shapes X Y (by omega) (by change u+v≤7 at room; omega) forward reverse
  · have vl : v≤u := by omega
    rw [min_eq_right vl,max_eq_left vl,edge,←cv,←cu,←num]
    exact oriented_shapes Y X (by omega) (by change u+v≤7 at room; omega) reverse forward

#print axioms low_pair_shapes_85
end Erdos23AdjacentNine.FiveSectors16
