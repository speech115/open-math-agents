import SixTripleBound16

/-! A six-cycle through different doubled neighbourhood classes excludes
the remaining edgeless-singleton profile. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCoreCycle16
open SixteenExchange (lows uniques fullRows)
open SixCycleQuot16 (Representatives)
open SixTripleBound16 (triples)
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem alternating : ∀ t : Finset (Fin 6),t.card=3 →
    (∀ i∈t,i+1∉t) → t={0,2,4} ∨ t={1,3,5} := by decide +kernel

/-- A spanning six-cycle leaves at most the two alternating independent triples. -/
theorem cycle_triples (D : Finset V) (g : Fin 6 ↪ V) (cover : univ.map g=D)
    (cycle : ∀ i,G.Adj (g i) (g (i+1))) : (triples G D).card≤2 := by
  classical
  let a := ({0,2,4} : Finset (Fin 6)).map g
  let b := ({1,3,5} : Finset (Fin 6)).map g
  have bounded : triples G D⊆{a,b} := by
    intro t tm
    obtain ⟨tD,ind⟩ := mem_filter.mp tm
    obtain ⟨sub,tc⟩ := mem_powersetCard.mp tD
    let u := univ.filter fun i => g i∈t
    have um (i) : i∈u ↔ g i∈t := by simp [u]
    have eq : u.map g=t := by
      ext v
      constructor
      · intro m; obtain ⟨i,im,rfl⟩ := mem_map.mp m; exact (um i).mp im
      · intro m; obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ sub m)
        exact mem_map.mpr ⟨i,(um i).mpr m,rfl⟩
    have sz : u.card=3 := (card_map ..).symm.trans ((congrArg card eq).trans tc)
    have alt := alternating u sz (fun i h n => ind _ ((um i).mp h) _ ((um _).mp n) (cycle i))
    rcases alt with ha|hb
    · exact mem_insert.mpr (Or.inl (eq.symm.trans (congrArg (Finset.map g) ha)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq.symm.trans (congrArg (Finset.map g) hb))))
  exact (card_le_card bounded).trans (by simpa using card_insert_le a {b})

/-- If a cycle of length six visits six repeated vertices with distinct
open neighbourhoods, the original graph has the required colouring. -/
theorem six_cycle_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (f : Fin 6 → V) (repeated : ∀ i,f i∉uniques G)
    (distinct : Function.Injective (fun i => G.neighborFinset (f i)))
    (cycle : ∀ i,G.Adj (f i) (f (i+1))) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let P := (uniques G)ᶜ
  obtain ⟨jc,_,uc,classes,_⟩ := FiveProfileCut16.only_six_pairs_85 G sat order mass cap types p dp bad
  obtain ⟨R⟩ := SixCycleQuot16.choose_representatives G P jc classes
  obtain ⟨_,_,one,rows⟩ := SixCycleCut16.only_edgeless_singletons_85 G sat order mass cap types p dp bad
  obtain ⟨A,sub,six,_,_⟩ := SixSkeleton16.realize_rows G sat R uc rows
  have min := SixTripleBound16.three_triples G (lows G) R.vertices one A sub six
  have lift (i) := R.covers (f i) (mem_compl.mpr (repeated i))
  choose h hm hn using lift
  let g : Fin 6 ↪ V := ⟨h,fun {i j} eq => distinct ((hn i).symm.trans ((congrArg (fun v : V => G.neighborFinset v) eq).trans (hn j)))⟩
  have cover : univ.map g=R.vertices := by
    apply eq_of_subset_of_card_le
    · intro v vm; obtain ⟨i,_,rfl⟩ := mem_map.mp vm; exact hm i
    · rw [R.count,card_map,card_univ,Fintype.card_fin]
  have same (i : Fin 6) (y : V) : G.Adj (g i) y ↔ G.Adj (f i) y := by
    rw [←G.mem_neighborFinset,←G.mem_neighborFinset]; exact hn i ▸ Iff.rfl
  have cyc (i) : G.Adj (g i) (g (i+1)) := (same i _).mpr ((same (i+1) _).mpr (cycle i).symm).symm
  have limit := cycle_triples G R.vertices g cover cyc
  omega

#print axioms cycle_triples
#print axioms six_cycle_cut_85
end Erdos23AdjacentNine.SixCoreCycle16
