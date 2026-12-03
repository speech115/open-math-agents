import FiveTripleClasses15

/-! A double class outside a square of repeated classes must either lie in
the four-vertex residual graph or form a forbidden triple-pair separator. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FiveTripleDistance15
open RepeatedLayout15 (repeated)
open TwinRegion85
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
open private neighbor_independent from AdjacentNine
open private all_repeated full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem attachment (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (ht : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (pc : (repeated G).card=12) (s q t : V) (sq : ¬G.Adj s q) (qt : ¬G.Adj q t)
    (st : G.Adj s t) (dq : G.degree q=8) (dt : G.degree t=8)
    (three : (twins G q).card=3) (two : (twins G t).card=2)
    (parts : repeated G⊆ends G s q∪(shared G s q∪twins G t)) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  have diff : N G q≠N G t := fun eq => sq (((same_adj G rfl eq).mpr st))
  apply MixedSeparator15.mixed_separator_cut_85 G sat order mass cap ht p dp pc q t diff qt dq dt three two
  · intro v vm
    by_contra ns
    have vp : v∈repeated G := mem_compl.mpr ns
    obtain ⟨qv,tv⟩ := mem_inter.mp vm
    rcases mem_union.mp (parts vp) with e|o
    · rcases mem_union.mp e with srow|qrow
      · exact sq (((same_adj G rfl (mem_filter.mp srow).2).mp ((G.mem_neighborFinset _ _).mp qv)).symm)
      · exact ((same_adj G rfl (mem_filter.mp qrow).2).mp ((G.mem_neighborFinset _ _).mp qv)).ne rfl
    · rcases mem_union.mp o with x|trow
      · exact neighbor_independent G sat.prop s t v ((G.mem_neighborFinset _ _).mpr st) (mem_inter.mp x).1 ((G.mem_neighborFinset _ _).mp tv)
      · exact ((same_adj G rfl (mem_filter.mp trow).2).mp ((G.mem_neighborFinset _ _).mp tv)).ne rfl
  · intro v vp
    rcases mem_union.mp (parts vp) with e|o
    · rcases mem_union.mp e with srow|qrow
      · exact mem_union_right _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr
          ((same_adj G rfl (mem_filter.mp srow).2).mpr st.symm)))
      · exact mem_union_left _ (mem_union_left _ qrow)
    · rcases mem_union.mp o with x|trow
      · exact mem_union_right _ (mem_union_left _ (mem_inter.mp x).2)
      · exact mem_union_left _ (mem_union_right _ trow)

/-- If the two triples are not adjacent they have precisely three common
vertices of two neighbourhood types. -/
theorem three_common_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (ht : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) (pc : (repeated G).card=12)
    (a b : V) (ap : a∈repeated G) (bp : b∈repeated G)
    (diff : N G a≠N G b) (non : ¬G.Adj a b) (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (others : ∀ x∈repeated G\ends G a b,(twins G x).card=2) :
    let X := shared G a b
    X.card=3 ∧ (X.image (N G)).card=2 ∧
      ∃ t z,(twins G t).card=2 ∧ z∈S G ∧ z∉twins G t ∧ X=insert z (twins G t) := by
  classical
  intro X
  let P := repeated G
  let E := ends G a b
  let D := rest G a b
  let U := around G a b
  have full := full_repeat G sat order mass cap ht p dp bad
  have H := region G sat a b diff non
  have da := full a ap
  have db := full b bp
  obtain ⟨sizes,few,info⟩ := TripleCommon85.shared_types_85 G sat order mass cap bad a b diff non da db ta tb
  change X.card=3 ∨ X.card=4 at sizes
  change (X.image (N G)).card≤2 at few
  have ec : E.card=6 := by rw [show E.card=_ from H.classes,ta,tb]
  have ep : E⊆P := union_subset
    (fun _ m => (FiveTripleClasses15.repeated_fibre G ap ▸ m : _∈P.filter _ ) |> mem_filter.mp |>.1)
    (fun _ m => (FiveTripleClasses15.repeated_fibre G bp ▸ m : _∈P.filter _ ) |> mem_filter.mp |>.1)
  have xu : X⊆U := fun _ m => mem_union_left _ (mem_inter.mp m).1
  have ex := H.separated.mono_right xu
  have fixed {x y} (eq : N G y=N G x) (xm : x∈X) : y∈X :=
    mem_inter.mpr ⟨symN G (eq.symm ▸ symN G (mem_inter.mp xm).1 : a∈N G y),
      symN G (eq.symm ▸ symN G (mem_inter.mp xm).2 : b∈N G y)⟩
  have capX (x) (xm : x∈X) : (twins G x).card≤2 := by
    by_cases xp : x∈P
    · exact (others x (mem_sdiff.mpr ⟨xp,fun em => Finset.disjoint_left.mp ex em xm⟩)).le
    · have sx : x∈S G := by by_contra h; exact xp (mem_compl.mpr h)
      have sub : twins G x⊆{x} := fun y m => mem_singleton.mpr ((mem_filter.mp sx).2 y (mem_filter.mp m).2)
      exact ((card_le_card sub).trans_eq (card_singleton x)).trans (by decide)
  have notFour (x4 : X.card=4) : False := by
    obtain ⟨d4,edge4,_⟩ := info x4
    change D.card=4 at d4
    change edgesOn G D=4 at edge4
    have xp := all_repeated G X x4 few capX
    let T := P\(E∪X)
    have exP := union_subset ep xp
    have tc : T.card=2 := by rw [show T=P\(E∪X) from rfl,card_sdiff_of_subset exP,card_union_of_disjoint ex,ec,x4,pc]
    obtain ⟨t,tm⟩ := card_pos.mp (show 0<T.card by omega)
    obtain ⟨tp,trem⟩ := mem_sdiff.mp tm
    have te : t∉E := fun m => trem (mem_union_left _ m)
    have tx : t∉X := fun m => trem (mem_union_right _ m)
    have two := others t (mem_sdiff.mpr ⟨tp,te⟩)
    have fixedE {v} (eq : N G v=N G t) (ve : v∈E) : t∈E := by
      rcases mem_union.mp ve with m|m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp m).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp m).2⟩)
    have eqT : twins G t=T := eq_of_subset_of_card_le (by
      intro v vm
      have eq := (mem_filter.mp vm).2
      have vp : v∈P := (mem_filter.mp (FiveTripleClasses15.repeated_fibre G tp ▸ vm)).1
      exact mem_sdiff.mpr ⟨vp,fun h => (mem_union.mp h).elim (fun ve => te (fixedE eq ve)) (fun vx => tx (fixed eq.symm vx))⟩) (by omega)
    have cover : P⊆E∪(X∪twins G t) := by
      intro v vp
      by_cases ve : v∈E
      · exact mem_union_left _ ve
      by_cases vx : v∈X
      · exact mem_union_right _ (mem_union_left _ vx)
      exact mem_union_right _ (mem_union_right _ (eqT.symm ▸ (mem_sdiff.mpr ⟨vp,fun h => (mem_union.mp h).elim ve vx⟩ : v∈T)))
    by_cases tu : t∈U
    · rcases mem_union.mp tu with at'|bt'
      · have qt : ¬G.Adj b t := fun h => tx (mem_inter.mpr ⟨at',(G.mem_neighborFinset _ _).mpr h⟩)
        exact bad (attachment G sat order mass cap ht p dp pc a b t non qt ((G.mem_neighborFinset _ _).mp at')
          db (full t tp) tb two cover)
      · have qt : ¬G.Adj a t := fun h => tx (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,bt'⟩)
        have swapped : P⊆ends G b a∪(shared G b a∪twins G t) := by
          simpa only [E,X,ends,shared,union_comm (twins G b) (twins G a),inter_comm (N G b) (N G a)] using cover
        exact bad (attachment G sat order mass cap ht p dp pc b a t (fun h => non h.symm) qt
          ((G.mem_neighborFinset _ _).mp bt') da (full t tp) ta two swapped)
    · have td : T⊆D := by
        intro v vm
        have eq := (mem_filter.mp (eqT.symm ▸ vm : v∈twins G t)).2
        apply mem_compl.mpr; intro h
        rcases mem_union.mp h with ve|vu
        · exact te (fixedE eq ve)
        · apply tu
          rcases mem_union.mp vu with va|vb
          · exact mem_union_left _ (symN G (eq ▸ symN G va : a∈N G t))
          · exact mem_union_right _ (symN G (eq ▸ symN G vb : b∈N G t))
      let Z := D\T
      have zc : Z.card=2 := by rw [show Z=D\T from rfl,card_sdiff_of_subset td,d4,tc]
      obtain ⟨i,j,ij,zeq⟩ := card_eq_two.mp zc
      have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
      obtain ⟨unique,n6,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
      have nz (v) : G.degree v≠6 := fun eq => notMem_empty v (card_eq_zero.mp n6 ▸ (mem_filter.mpr ⟨mem_univ v,eq⟩ : v∈univ.filter fun x => G.degree x=6))
      have pair : 12≤G.degree i+G.degree j := by
        have notBoth : ¬(G.degree i=5 ∧ G.degree j=5) := fun h => ij ((unique i h.1).trans (unique j h.2).symm)
        have := floor i; have := floor j; have := nz i; have := nz j; omega
      have ds : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
      have sumE : (∑ v∈E,G.degree v)=48 := by
        rw [sum_congr rfl (fun v vm => full v (ep vm)),sum_const,Nat.nsmul_eq_mul,ec]
      have sumT : (∑ v∈T,G.degree v)=16 := by
        rw [sum_congr rfl (fun v vm => full v (mem_sdiff.mp vm).1),sum_const,Nat.nsmul_eq_mul,tc]
      have sumZ : (∑ v∈Z,G.degree v)=G.degree i+G.degree j := by rw [zeq,sum_pair ij]
      have split := sum_sdiff (f:=fun x => G.degree x) td
      change (∑ v∈Z,G.degree v)+_= _ at split
      have cut := cut_volume G a b H
      change lossOn G univ (fun x => decide (x∈E∪D))+2*(∑ x∈E∪D,G.degree x)=2*G.edgeFinset.card+4*edgesOn G D at cut
      rw [sum_union ds,sumE,mass,edge4] at cut
      rw [sumZ,sumT] at split
      exact bad ⟨fun x => decide (x∈E∪D),by omega⟩
  have xc := sizes.resolve_right notFour
  have two : (X.image (N G)).card=2 := by
    by_contra off
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<X.card by omega)
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_image_of_mem (N G) xm))
      (by rw [card_singleton]; omega)
    have sub : X⊆twins G x := fun v vm => mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (eq.symm ▸ mem_image_of_mem (N G) vm)⟩
    have le := (card_le_card sub).trans (capX x xm); omega
  have existsRep : ∃ t∈X,t∈P := by
    by_contra! none
    have inj : Set.InjOn (N G) X := by
      intro x xm y ym eq
      have sy : y∈S G := by by_contra h; exact none y ym (mem_compl.mpr h)
      exact (mem_filter.mp sy).2 x eq
    have eq := card_image_of_injOn inj
    omega
  obtain ⟨t,tm,tp⟩ := existsRep
  have pair := others t (mem_sdiff.mpr ⟨tp,fun em => Finset.disjoint_left.mp ex em tm⟩)
  have inc : twins G t⊆X := fun v vm => fixed (mem_filter.mp vm).2 tm
  have one : (X\twins G t).card=1 := by rw [card_sdiff_of_subset inc,xc,pair]
  obtain ⟨z,only⟩ := card_eq_one.mp one
  obtain ⟨zx,zt⟩ := mem_sdiff.mp (only.symm ▸ mem_singleton_self z : z∈X\twins G t)
  have single : z∈S G := mem_filter.mpr ⟨mem_univ _,fun v eq => mem_singleton.mp
    (only ▸ (mem_sdiff.mpr ⟨fixed eq zx,fun m => zt (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp m).2⟩)⟩ : v∈X\twins G t))⟩
  have union := sdiff_union_of_subset inc
  rw [only,singleton_union] at union
  exact ⟨xc,two,t,z,pair,single,zt,union.symm⟩

/-- In the five-class profile the two triples are adjacent, or their common
neighbours are precisely a double class and one singleton vertex. -/
theorem five_class_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    ∃ a b,N G a≠N G b ∧ (twins G a).card=3 ∧ (twins G b).card=3 ∧
      (∀ x∈repeated G\ends G a b,(twins G x).card=2) ∧
      (G.Adj a b ∨ (¬G.Adj a b ∧ ∃ t z,(twins G t).card=2 ∧ z∈S G ∧ z∉twins G t ∧
        shared G a b=insert z (twins G t))) := by
  obtain ⟨pc,a,ap,b,bp,ne,ta,tb,others⟩ := FiveTripleClasses15.two_triples_85 G sat order mass cap types p dp five bad
  refine ⟨a,b,ne,ta,tb,others,?_⟩
  by_cases adj : G.Adj a b
  · exact Or.inl adj
  · exact Or.inr ⟨adj,(three_common_85 G sat order mass cap (by omega) p dp bad pc a b ap bp ne adj ta tb others).2.2⟩

#print axioms three_common_85
#print axioms five_class_frontier_85
end Erdos23AdjacentNine.FiveTripleDistance15
