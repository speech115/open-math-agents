import FullTripleTwentyFour85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwentyThreeExterior85
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open private mask mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private crosses from SixBipartition16
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If a 23-edge exterior has a vertex of exterior degree at most three,
the same balanced five-by-five geometry is necessary for an obstruction. -/
theorem balanced_or_min_four (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {A B : Finset V}
    (F : Frame G A B) (mass : edgesOn G B=23) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ x∈B,4≤(mask G B x).card) ∨
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ (mask G B s).card=5 ∧ (mask G B t).card=5 ∧
      (B\(mask G B s∪mask G B t)).card=1 := by
  classical
  by_cases high : ∀ x∈B,4≤(mask G B x).card
  · exact Or.inl high
  right
  push Not at high
  obtain ⟨w,wb,low⟩ := high
  let H := B.filter fun x => 5≤(mask G B x).card
  let Q := B\H
  have sub : H⊆B := filter_subset _ _
  have cov : H∪Q=B := union_sdiff_of_subset sub
  have sep : Disjoint H Q := disjoint_sdiff_self_right
  have n := card_union_of_disjoint sep
  rw [cov,F.sizeB] at n
  have edge : ∃ s∈H,∃ t∈H,G.Adj s t := by
    by_contra! ind
    have ih : Independent G H := ind
    have wq : w∈Q := mem_sdiff.mpr ⟨wb,fun m => by have h := (mem_filter.mp m).2; omega⟩
    have upper (x) (h : x∈Q) : (mask G B x).card≤4 := by
      have no : ¬5≤(mask G B x).card := fun j => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,j⟩)
      omega
    have lt := sum_lt_sum upper ⟨w,wq,low⟩
    rw [sum_const,Nat.nsmul_eq_mul] at lt
    have vol : (∑ x∈B,(mask G B x).card)=2*edgesOn G B := FiveHighParts.induced_volume G B
    have parts := sum_union (f:=fun x => (mask G B x).card) sep
    rw [cov,vol,mass] at parts
    have e := PairTransversal15.edge_union G Q H sep.symm
    rw [union_comm Q H,cov,mass,DenseExterior85.zero G H ih] at e
    have masks (x) (hx : x∈H) : (mask G Q x).card=(mask G B x).card :=
      congrArg Finset.card ((cov ▸ crosses G H Q ih x hx).symm)
    rw [sum_congr rfl masks] at e
    have cost := TripleExteriorFrame85.shore G F cap H sub ih
    rw [mass] at cost
    change _≤16*H.card+4*edgesOn G Q at cost
    exact bad ⟨fun x => decide (x∈A∪H),by omega⟩
  obtain ⟨s,sh,t,th,st⟩ := edge
  let X := mask G B s
  let Y := mask G B t
  have hx : 5≤X.card := (mem_filter.mp sh).2
  have hy : 5≤Y.card := (mem_filter.mp th).2
  have dis : Disjoint X Y := mask_disjoint G tri B st
  have inc : X∪Y⊆B := union_subset inter_subset_right inter_subset_right
  have size := card_union_of_disjoint dis
  have le := card_le_card inc
  have nb := F.sizeB
  by_cases full : X∪Y=B
  · exfalso
    have shore (P R : Finset V) (ip : Independent G P) (ir : Independent G R)
        (d : Disjoint P R) (cover : P∪R=B) (small : P.card≤5) : False := by
      have isub : P⊆B := cover ▸ subset_union_left
      have eq : B\P=R := by rw [←cover]; exact union_sdiff_cancel_left d
      have cost := TripleExteriorFrame85.shore G F cap P isub ip
      rw [mass,eq,DenseExterior85.zero G R ir] at cost
      exact bad ⟨fun x => decide (x∈A∪P),by omega⟩
    have ix : Independent G X := fun x xm y ym => neighbor_independent G tri s x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
    have iy : Independent G Y := fun x xm y ym => neighbor_independent G tri t x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
    by_cases small : X.card≤5
    · exact shore X Y ix iy dis full small
    · exact shore Y X iy ix dis.symm (by rwa [union_comm]) (by omega)
  · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,full⟩)
    refine ⟨s,sub sh,t,sub th,st,show X.card=5 by omega,show Y.card=5 by omega,?_⟩
    change (B\(X∪Y)).card=1
    rw [card_sdiff_of_subset inc]; omega

#print axioms balanced_or_min_four
end Erdos23AdjacentNine.TwentyThreeExterior85
