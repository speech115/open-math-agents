import FullRowCopies22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ShortfallOneCut22
open FiveTotals16 (edgesOn)
open ExteriorBalance22 (high shortfall)
open ExteriorRowMove85 (fiber)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- When the total exterior shortfall is at most one, seven or more
full rows must fit into at most three types, each with capacity two
under a cut obstruction. -/
theorem cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (small : shortfall G (exterior G a)≤1) (X : Finset V) (xb : X⊆exterior G a)
    (xc : X.card=5) (ix : Independent G X) (ceiling : ∀ x∈X,(mask G (exterior G a) x).card≤4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G a
  let B := exterior G a
  let Y := B\X
  let H := A.filter fun w => G.degree w=8
  let K (P : Finset V) := H.filter fun w => mask G B w=P
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have yc : Y.card=6 := by rw [show Y=B\X from rfl,card_sdiff_of_subset xb,F.sizeB,xc]
  have dis : Disjoint X Y := disjoint_sdiff_self_right
  have cover : X∪Y=B := union_sdiff_of_subset xb
  have vol := FiveSets23.independent_volume G B X xb ix
  have upper := sum_le_sum (s:=X) (fun i hi => ceiling i hi)
  rw [sum_const,Nat.nsmul_eq_mul,xc] at upper
  change edgesOn G B=22 at m
  change edgesOn G Y+(∑ x∈X,(mask G B x).card)=edgesOn G B at vol
  change (∑ x∈X,(mask G B x).card)≤5*4 at upper
  have two : 2≤edgesOn G Y := by omega
  have sizeH : 7≤H.card := by
    have upper := sum_le_sum (s:=A) (fun x _ => show G.degree x≤7+(if G.degree x=8 then 1 else 0) by
      have := cap x; split <;> omega)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,F.sizeA,sum_boole] at upper
    change (∑ x∈A,G.degree x)≤8*7+H.card at upper
    have total := F.sumA
    change (∑ x∈A,G.degree x)+edgesOn G B=85 at total; omega
  have five {w} (wh : w∈H) : (mask G B w).card=5 := by
    have d := F.degreeA w (mem_filter.mp wh).1
    change G.degree w=3+(mask G B w).card at d
    have := (mem_filter.mp wh).2; omega
  have independent (w : V) : Independent G (mask G B w) := fun i hi j hj =>
    neighbor_independent G sat.prop w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have capacity (P : Finset V) : (K P).card≤2 := by
    by_cases pos : (K P).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp pos]
    obtain ⟨w,wm⟩ := pos
    obtain ⟨wh,row⟩ := mem_filter.mp wm
    have pb : P⊆B := row ▸ inter_subset_right
    have pc := row ▸ five wh
    have eq := FiveSets23.independent_volume G B P pb (row ▸ independent w)
    have lo := ShortfallBudget22.lower G pb
    change shortfall G B≤1 at small
    have off : edgesOn G (B\P)≤3 := by rw [pc] at lo; omega
    have sub : K P⊆fiber G A B P := fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact (card_le_card sub).trans (FullRowCopies22.at_most_two G sat order mass cap many a deg three m bad P pc off)
  have dom : SingleContact23.Dominates G A B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  have shapes {w} (wh : w∈H) := ShortfallFiveRows22.shape G dis cover xc yc ix m small
    (S:=mask G B w) inter_subset_right (independent w) (five wh) (ContactLedger22.maximal_row G dom (mem_filter.mp wh).1)
  by_cases witness : ∃ r∈Y,Independent G (Y.erase r)
  · obtain ⟨r,rm,ir⟩ := witness
    let C := (K X∪K (Y.erase r))∪K (insert r (X\mask G X r))
    have sub : H⊆C := by
      intro w wh
      rcases shapes wh with k|⟨j,jm,ij,h|h⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨wh,k⟩))
      · obtain rfl := ShortfallBudget22.unique_cover G rm two ir ij
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨wh,h⟩))
      · obtain rfl := ShortfallBudget22.unique_cover G rm two ir ij
        exact mem_union_right _ (mem_filter.mpr ⟨wh,h⟩)
    have hi := (card_le_card sub).trans (card_union_le ..)
    have sp := card_union_le (K X) (K (Y.erase r))
    have c1 := capacity X; have c2 := capacity (Y.erase r); have c3 := capacity (insert r (X\mask G X r))
    omega
  · have sub : H⊆K X := fun w wh => mem_filter.mpr ⟨wh,(shapes wh).resolve_right (fun ⟨j,jm,ij,_⟩ => witness ⟨j,jm,ij⟩)⟩
    have n := (card_le_card sub).trans (capacity X); omega

#print axioms cut
end Erdos23AdjacentNine.ShortfallOneCut22
