import BalancedObstruction85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneContactGate85
open TripleExteriorFrame85 (Frame exterior)
open BalancedHoles85 (Layout)
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask Independent from AdjacentNine
open private SingleTripleDense85.improve from SingleTripleDense85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A maximal exterior row through an endpoint t of the balanced edge
is completely determined by whether it contains z. -/
theorem endpoint_row (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {a t w z : V} {X Y : Finset V} (L : Layout G (exterior G a) X Y z)
    (ty : mask G (exterior G a) t=Y) (wa : w∈N G a) (wt : G.Adj w t) :
    let R := mask G (exterior G a) w
    R=X ∨ R=(X\mask G X z)∪{z} := by
  classical
  intro R
  let B := exterior G a
  have sub : X⊆exterior G a := L.cover ▸ subset_trans subset_union_left subset_union_left
  have noY {y} (yr : y∈R) (hy : y∈Y) : False := by
    have m : y∈mask G B t := ty.symm ▸ hy
    exact sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨wt,(G.mem_neighborFinset _ _).mp (mem_inter.mp yr).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩)
  have loc {x} (h : x∈R) : x∈X ∨ x=z := by
    rcases mem_union.mp (L.cover.symm ▸ (mem_inter.mp h).2) with m|j
    · exact Or.inl ((mem_union.mp m).resolve_right (noY h))
    · exact Or.inr (mem_singleton.mp j)
  have miss {x} (hx : x∈X) (no : x∉R) : z∈R ∧ G.Adj x z := by
    have notAdj : ¬G.Adj w x := fun e => no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,sub hx⟩)
    obtain ⟨y,yr,xy⟩ := ExteriorTypes85.dominates G sat wa (sub hx) notAdj
    have yz := (loc yr).resolve_left (fun hy => L.ix x hx y hy xy)
    exact yz ▸ ⟨yr,xy⟩
  by_cases zr : z∈R
  · right; ext x
    constructor
    · intro xr
      rcases loc xr with h|e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun xu => sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp zr).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp xr).1,
            (G.mem_neighborFinset _ _).mp (mem_inter.mp xu).1⟩)⟩)
      · exact mem_union_right _ (mem_singleton.mpr e)
    · intro m; rcases mem_union.mp m with hx|one
      · by_contra no
        have j := miss (mem_sdiff.mp hx).1 no
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr j.2.symm,(mem_sdiff.mp hx).1⟩)
      · exact mem_singleton.mp one ▸ zr
  · left; exact Subset.antisymm (fun x xr => (loc xr).resolve_right (fun e => zr (e ▸ xr)))
      (fun _ hx => by_contra fun no => zr (miss hx no).1)

/-- With one attachment on Y, the endpoint in X has three common-neighbour
contacts. Each sees z and all of X except its z-neighbours. -/
theorem gate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (a : V)
    (cap : ∀ x,G.degree x≤8) (F : Frame G (N G a) (exterior G a)) (mass : edgesOn G (exterior G a)=24)
    {X Y : Finset V} {z t : V} (L : Layout G (exterior G a) X Y z) (tx : t∈X)
    (ty : mask G (exterior G a) t=Y) (one : (mask G Y z).card=1)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (mask G (N G a) t).card=3 ∧
    (∀ w∈mask G (N G a) t,mask G (exterior G a) w=(X\mask G X z)∪{z}) ∧
    (mask G X z).card≤2 := by
  classical
  let A := N G a
  let B := exterior G a
  let H := mask G A t
  let U := mask G X z
  have ⟨full,cost⟩ := BalancedObstruction85.full_shore G F L cap mass one bad
  have tb : t∈exterior G a := L.cover ▸ mem_union_left _ (mem_union_left _ tx)
  have td := F.degreeB t tb
  rw [ty,L.right_size,full t tx] at td
  have hc : H.card=3 := by change 8=H.card+5 at td; omega
  have rows (w) (wh : w∈H) : mask G B w=(X\U)∪{z} := by
    have wa : w∈A := (mem_inter.mp wh).2
    have wt := ((G.mem_neighborFinset _ _).mp (mem_inter.mp wh).1).symm
    rcases endpoint_row G sat L ty wa wt with h|h
    · exfalso
      have incl : X⊆mask G (A∪X) w := by
        intro x hx
        have m : x∈mask G B w := h.symm ▸ hx
        exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_right _ hx⟩
      have gain := SingleTripleDense85.improve G (A∪X) w (mem_union_left _ wa) (cap w)
        (L.left_size ▸ card_le_card incl)
      change lossOn G univ (fun x => decide (x∈A∪X))=36 at cost
      exact bad ⟨fun x => decide (x∈(A∪X).erase w),by omega⟩
    · exact h
  refine ⟨hc,rows,?_⟩
  have zx : z∉X := fun h => L.out (mem_union_left _ h)
  have ds : Disjoint (X\U) {z} := disjoint_singleton_right.mpr fun m => zx (mem_sdiff.mp m).1
  have u5 : U.card<5 := L.uxlt
  have d (w) (wh : w∈H) : G.degree w=3+(5-U.card)+1 := by
    have d := F.degreeA w (mem_inter.mp wh).2
    change G.degree w=3+(mask G B w).card at d
    rw [rows w wh,card_union_of_disjoint ds,card_singleton,card_sdiff_of_subset (show U⊆X from inter_subset_right),L.left_size] at d; omega
  have ha : H⊆A := inter_subset_right
  have sum := sum_sdiff (f:=fun x => G.degree x) ha
  rw [sum_congr (s₁:=H) rfl d,sum_const,Nat.nsmul_eq_mul,hc] at sum
  have bound := sum_le_sum (s:=A\H) (fun w _ => cap w)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset ha,hc,show A.card=8 from F.sizeA] at bound
  have total := F.sumA
  change (∑ x∈A,G.degree x)+edgesOn G (exterior G a)=85 at total
  change U.card≤2
  omega

#print axioms endpoint_row
#print axioms gate
end Erdos23AdjacentNine.OneContactGate85
