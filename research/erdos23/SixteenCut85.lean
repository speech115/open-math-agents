import SixNamedRows16

/-! Exclude both residual skeletons and obtain the colouring for
sixteen distinct open neighbourhoods. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixteenCut85
open SixteenExchange (lows uniques)
open SixCoreShapes16 (Label neighbours)
open SixCoreParity16 (Low Row rows)
open SixActualShapes16 (Layout)
open SixNamedRows16 (tag)
open private six_distinct from SixNamedRows16
open private pairwise parity room from SixCoreParity16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem low_degree (g : SixLowLabels16.Naming G (lows G)) (i : Low) :
    (G.neighborFinset (g.f i)∩lows G).card=(if i<2 then 1 else 0) := by
  classical
  let t : Finset Low := univ.filter fun j => (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
  have eq : t.map g.f=G.neighborFinset (g.f i)∩lows G := by
    ext v; constructor
    · intro m; obtain ⟨j,jm,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((g.edges i j).mpr (mem_filter.mp jm).2),
        (congrArg (fun S : Finset V => g.f j∈S) g.cover).mp (mem_map_of_mem _ (mem_univ _))⟩
    · intro m; obtain ⟨iv,vl⟩ := mem_inter.mp m
      obtain ⟨j,_,rfl⟩ := mem_map.mp (g.cover.symm ▸ vl)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(g.edges i j).mp ((G.mem_neighborFinset _ _).mp iv)⟩,rfl⟩
  rw [←eq,card_map]
  fin_cases i <;> decide +kernel

private theorem contradiction (M : Layout G) : False := by
  classical
  obtain ⟨g⟩ := SixLowLabels16.name_edge G (lows G) M.lowCount M.lowEdge
  obtain ⟨b,a,a',c,d,shape,eq⟩ := SixNamedRows16.arrange M g
  let rs := rows b a a' c d
  let F := M.family
  let repr := tag M g
  have nodup : rs.Nodup := six_distinct b a a' c d
  have inj : Set.InjOn repr (↑F) := by
    apply card_image_iff.mp
    change (M.family.image (tag M g)).card=M.family.card
    rw [←eq,List.toFinset_card_of_nodup nodup,M.six]; rfl
  have count (p : Row → Bool) : (rs.filter p).length=(F.filter fun s => p (repr s)=true).card := by
    rw [←List.toFinset_card_of_nodup (nodup.filter p),List.toFinset_filter]
    change ((rows b a a' c d).toFinset.filter _).card=_
    rw [eq,filter_image]
    exact card_image_of_injOn (fun x xm y ym => inj (mem_filter.mp xm).1 (mem_filter.mp ym).1)
  have pull {z : Row} (zm : z∈rs) : ∃ s∈F,repr s=z := mem_image.mp (eq ▸ List.mem_toFinset.mpr zm)
  have low (i : Low) {s} : i∈(repr s).2 ↔ g.f i∈s := by simp [repr,tag,SixLowLabels16.trace]
  have rep (i : Label) {s} : i∈(repr s).1 ↔ M.label i∈s := by simp [repr,tag]
  apply SixCoreParity16.no_pattern b a a' c d
  · change rs.all _=true
    apply List.all_eq_true.mpr; intro z zm; apply List.all_eq_true.mpr; intro w wm
    apply decide_eq_true
    obtain ⟨s,sm,rfl⟩ := pull zm; obtain ⟨t,tm,rfl⟩ := pull wm
    obtain ⟨v,vs,vt⟩ := Finset.not_disjoint_iff.mp (M.intersect _ sm _ tm)
    have vx := mem_powerset.mp (mem_filter.mp (M.members sm)).1 vs
    rcases mem_union.mp vx with vl|vd
    · obtain ⟨i,_,rfl⟩ := mem_map.mp (g.cover.symm ▸ vl)
      exact Or.inr (Finset.not_disjoint_iff.mpr ⟨i,(low i).mpr vs,(low i).mpr vt⟩)
    · obtain ⟨i,_,rfl⟩ := mem_map.mp (M.cover.symm ▸ vd)
      exact Or.inl (Finset.not_disjoint_iff.mpr ⟨i,(rep i).mpr vs,(rep i).mpr vt⟩)
  · unfold parity
    apply List.all_eq_true.mpr; intro i _; apply decide_eq_true
    have lm : g.f i∈lows G := (congrArg (fun S : Finset V => g.f i∈S) g.cover).mp (mem_map_of_mem _ (mem_univ _))
    have h := M.lowParity _ lm
    rw [low_degree G g i] at h
    have rc := count (fun r => decide (i∈r.2))
    simp only [decide_eq_true_eq,low] at rc
    exact (congrArg (fun x => ((if i<2 then 1 else 0)+x)%2) rc).trans h
  · unfold room
    apply List.all_eq_true.mpr; intro j _; apply decide_eq_true
    let lowList : List Low := [0,1,2,3]
    let free := lowList.filter fun i => rs.all (fun r => decide (j∉r.1 ∨ i∉r.2))
    have lcover : lowList.toFinset=univ := by decide
    have ln : lowList.Nodup := by decide
    have bound : (G.neighborFinset (M.label j)∩lows G).card≤free.length := by
      rw [←List.toFinset_card_of_nodup (ln.filter _),←card_map g.f]
      apply card_le_card
      intro v vm; obtain ⟨jv,vl⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_map.mp (g.cover.symm ▸ vl)
      apply mem_map_of_mem
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_toFinset.mp (lcover.symm ▸ mem_univ i),List.all_eq_true.mpr ?_⟩
      intro r rm; apply decide_eq_true
      obtain ⟨s,sm,rfl⟩ := pull rm
      by_cases jr : j∈(repr s).1
      · refine Or.inr (fun il => ?_)
        exact (mem_filter.mp (M.members sm)).2.2.2.1 _ ((rep j).mp jr) _ ((low i).mp il) ((G.mem_neighborFinset _ _).mp jv)
      · exact Or.inl jr
    have core : (neighbours M.shape j).map M.label=G.neighborFinset (M.label j)∩M.reps.vertices := by
      ext v; constructor
      · intro m; obtain ⟨i,im,rfl⟩ := mem_map.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((M.edges j i).mpr im),
          (congrArg (fun S : Finset V => M.label i∈S) M.cover).mp (mem_map_of_mem _ (mem_univ _))⟩
      · intro h; obtain ⟨jv,vd⟩ := mem_inter.mp h; obtain ⟨i,_,rfl⟩ := mem_map.mp (M.cover.symm ▸ vd)
        exact mem_map.mpr ⟨i,(M.edges j i).mp ((G.mem_neighborFinset _ _).mp jv),rfl⟩
    have cc := congrArg card core; rw [card_map] at cc
    have rc := count (fun r => decide (j∈r.1))
    simp only [decide_eq_true_eq,rep] at rc
    have bal := M.degree _ ((congrArg (fun S : Finset V => M.label j∈S) M.cover).mp (mem_map_of_mem _ (mem_univ j)))
    change 8≤2*(neighbours (if b then 4 else 1) j).card+(rs.filter (fun r => decide (j∈r.1))).length+free.length
    rw [←shape,cc,rc]
    change (F.filter (fun s => M.label j∈s)).card+_+_=8 at bal
    omega

/-- With sixteen distinct open neighbourhoods, a maximal triangle-free
graph of the specified order, size and degrees always has the target cut. -/
theorem sixteen_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨M⟩ := SixActualShapes16.two_actual_shapes_85 G sat order mass cap types p dp bad
  exact contradiction G M

#print axioms sixteen_cut_85

/-- The degree-five, 85-edge branch is settled for at least sixteen
different open neighbourhoods. -/
theorem sixteen_or_more_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 16≤(univ.image (fun v => G.neighborFinset v)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases eq : (univ.image (fun v => G.neighborFinset v)).card=16
  · exact sixteen_cut_85 G sat order mass cap eq p dp
  · exact FiveFinish17.seventeen_types_cut_85 G sat order mass cap (by omega) p dp

#print axioms sixteen_or_more_cut_85
end Erdos23AdjacentNine.SixteenCut85
