import SixClassDistances15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.MixedWingBudget15
open TripleWing15 (outer)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask mask_disjoint general_cut FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For adjacent classes of sizes three and two, put both classes and the six
outside vertices on the same side. The classes send 28 edges across. -/
theorem terminal_cut (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    {a b} (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=2)
    (full : ∀ v∈outer G a b,G.degree v=8) (few : edgesOn G (outer G a b)≤4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let A := N G a
  let B := N G b
  let D := outer G a b
  let E := twins G a ∪ twins G b
  let Z := E∪D
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G tri univ adj
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans da
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans db
  have dc : D.card=6 := by rw [show D=(A∪B)ᶜ from rfl,card_compl,order,card_union_of_disjoint ab,ac,bc]
  have ea : twins G a⊆B := fun v vm => symN G ((mem_filter.mp vm).2.symm ▸ (G.mem_neighborFinset _ _).mpr adj)
  have eb : twins G b⊆A := fun v vm => symN G ((mem_filter.mp vm).2.symm ▸ (G.mem_neighborFinset _ _).mpr adj.symm)
  have cls : Disjoint (twins G a) (twins G b) := ab.symm.mono ea eb
  have eu : E⊆A∪B := union_subset (ea.trans subset_union_right) (eb.trans subset_union_left)
  have ed : Disjoint E D := disjoint_compl_right.mono_left eu
  have ai : A∩Z=twins G b := by
    ext v
    constructor
    · rintro m
      obtain ⟨va,vz⟩ := mem_inter.mp m
      rcases mem_union.mp vz with ve|vd
      · exact (mem_union.mp ve).resolve_left (fun va' => Finset.disjoint_left.mp ab va (ea va'))
      · exact False.elim (mem_compl.mp vd (mem_union_left B va))
    · intro vtb; exact mem_inter.mpr ⟨eb vtb,mem_union_left _ (mem_union_right _ vtb)⟩
  have bi : B∩Z=twins G a := by
    ext v
    constructor
    · rintro m
      obtain ⟨vb,vz⟩ := mem_inter.mp m
      rcases mem_union.mp vz with ve|vd
      · exact (mem_union.mp ve).resolve_right (fun vb' => Finset.disjoint_left.mp ab (eb vb') vb)
      · exact False.elim (mem_compl.mp vd (mem_union_right A vb))
    · intro vta; exact mem_inter.mpr ⟨ea vta,mem_union_left _ (mem_union_left _ vta)⟩
  have ad := card_sdiff_add_card_inter A Z
  have bd := card_sdiff_add_card_inter B Z
  rw [ai,tb,ac] at ad
  rw [bi,ta,bc] at bd
  have t1 (x) (xm : x∈twins G a) : (N G x\Z).card=6 := by rw [show N G x=A from (mem_filter.mp xm).2]; omega
  have t2 (x) (xm : x∈twins G b) : (N G x\Z).card=5 := by rw [show N G x=B from (mem_filter.mp xm).2]; omega
  have ein : (∑ x∈E,(N G x\Z).card)=28 := by
    rw [sum_union cls,sum_congr rfl t1,sum_congr rfl t2,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,ta,tb]
  have boundary (x) (xd : x∈D) : (N G x\Z).card+(mask G D x).card=8 := by
    have iz : N G x∩Z=mask G D x := by
      ext v
      constructor
      · intro m
        obtain ⟨vx,vz⟩ := mem_inter.mp m
        refine mem_inter.mpr ⟨vx,(mem_union.mp vz).resolve_left (fun ve => ?_)⟩
        apply mem_compl.mp xd
        rcases mem_union.mp ve with left|right
        · exact mem_union_left _ ((mem_filter.mp left).2 ▸ symN G vx)
        · exact mem_union_right _ ((mem_filter.mp right).2 ▸ symN G vx)
      · intro m
        exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_right _ (mem_inter.mp m).2⟩
    simpa only [iz,G.card_neighborFinset_eq_degree,full x xd] using card_sdiff_add_card_inter (N G x) Z
  have volume : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have dsum := sum_congr (s₁:=D) rfl boundary
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,dc,volume] at dsum
  have count := general_cut G Z
  rw [sum_union ed,ein,mass] at count
  change edgesOn G D≤4 at few
  change (∑ x∈D,(G.neighborFinset x\Z).card)+2*edgesOn G D=48 at dsum
  change lossOn G univ (fun x => decide (x∈Z))+2*(28+(∑ x∈D,(G.neighborFinset x\Z).card))=170 at count
  exact ⟨fun x => decide (x∈Z),by omega⟩

#print axioms terminal_cut
end Erdos23AdjacentNine.MixedWingBudget15
