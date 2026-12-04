import SingleTripleDense85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwentyFourExterior85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open private mask mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private crosses from SixBipartition16
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At 24 exterior edges, failure even of a sixteen-edge cut forces an
edge whose two exterior neighbourhoods have size five each and miss just
one vertex between them. -/
theorem balanced_edge (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {A B : Finset V}
    (F : Frame G A B) (mass : edgesOn G B=24) (bad : ¬∃ c : V → Bool,lossOn G univ c≤32) :
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ (mask G B s).card=5 ∧ (mask G B t).card=5 ∧
      (B\(mask G B s∪mask G B t)).card=1 := by
  classical
  let H := B.filter fun x => 5≤(mask G B x).card
  let Q := B\H
  have sub : H⊆B := filter_subset _ _
  have cov : H∪Q=B := union_sdiff_of_subset sub
  have sep : Disjoint H Q := disjoint_sdiff_self_right
  have edge : ∃ s∈H,∃ t∈H,G.Adj s t := by
    by_contra! ind
    have ih : Independent G H := ind
    have bnd := sum_le_sum (s:=Q) (fun x hx => show (mask G B x).card≤4 by
      have off := (mem_sdiff.mp hx).2
      have h : ¬5≤(mask G B x).card := fun ge => off (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,ge⟩)
      omega)
    rw [sum_const,Nat.nsmul_eq_mul] at bnd
    have vol : (∑ x∈B,(mask G B x).card)=2*edgesOn G B := FiveHighParts.induced_volume G B
    have parts := sum_union (f:=fun x => (mask G B x).card) sep
    rw [cov,vol,mass] at parts
    have e := PairTransversal15.edge_union G Q H sep.symm
    rw [union_comm Q H,cov,mass,DenseExterior85.zero G H ih] at e
    have masks (x) (hx : x∈H) : (mask G Q x).card=(mask G B x).card := by
      exact congrArg Finset.card ((cov ▸ crosses G H Q ih x hx).symm)
    rw [sum_congr rfl masks] at e
    have n := card_union_of_disjoint sep
    rw [cov,F.sizeB] at n
    have cut := TripleExteriorFrame85.shore G F cap H sub ih
    rw [mass] at cut
    change _≤16*H.card+4*edgesOn G Q at cut
    exact bad ⟨fun x => decide (x∈A∪H),by omega⟩
  obtain ⟨s,sh,t,th,st⟩ := edge
  let X := mask G B s
  let Y := mask G B t
  have hx : 5≤X.card := (mem_filter.mp sh).2
  have hy : 5≤Y.card := (mem_filter.mp th).2
  have dis : Disjoint X Y := mask_disjoint G tri B st
  have incl : X∪Y⊆B := union_subset inter_subset_right inter_subset_right
  have n := card_union_of_disjoint dis
  have le := card_le_card incl
  have nb := F.sizeB
  by_cases full : X∪Y=B
  · exfalso
    have shore (P R : Finset V) (ip : Independent G P) (ir : Independent G R)
        (d : Disjoint P R) (cover : P∪R=B) (small : P.card≤5) : False := by
      have inc : P⊆B := cover ▸ subset_union_left
      have eq : B\P=R := by rw [←cover]; exact union_sdiff_cancel_left d
      have cut := TripleExteriorFrame85.shore G F cap P inc ip
      rw [mass,eq,DenseExterior85.zero G R ir] at cut
      exact bad ⟨fun x => decide (x∈A∪P),by omega⟩
    have ix : Independent G X := fun x xm y ym => neighbor_independent G tri s x y
      (mem_inter.mp xm).1 (mem_inter.mp ym).1
    have iy : Independent G Y := fun x xm y ym => neighbor_independent G tri t x y
      (mem_inter.mp xm).1 (mem_inter.mp ym).1
    by_cases small : X.card≤5
    · exact shore X Y ix iy dis full small
    · exact shore Y X iy ix dis.symm (by rwa [union_comm]) (by omega)
  · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,full⟩)
    refine ⟨s,sub sh,t,sub th,st,show X.card=5 by omega,show Y.card=5 by omega,?_⟩
    change (B\(X∪Y)).card=1
    rw [card_sdiff_of_subset incl]; omega

#print axioms balanced_edge
end Erdos23AdjacentNine.TwentyFourExterior85
