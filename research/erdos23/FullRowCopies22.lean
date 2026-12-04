import ShortfallFiveRows22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullRowCopies22
open FiveTotals16 (edgesOn)
open ExteriorRowMove85 (fiber)
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open private mask Independent neighbor_independent from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- On A, the exterior row determines the entire twin class. -/
theorem exact_class (tri : G.CliqueFree 3) {a w : V} (wa : w∈N G a) :
    twins G w=fiber G (N G a) (exterior G a) (mask G (exterior G a) w) := by
  classical
  ext j
  constructor
  · intro jm
    have eq := (mem_filter.mp jm).2
    exact mem_filter.mpr ⟨symN G (eq.symm ▸ symN G wa),congrArg (fun S : Finset V => S∩exterior G a) eq⟩
  · intro jm
    obtain ⟨ja,eq⟩ := mem_filter.mp jm
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ExteriorTypes85.common_row G tri ja,ExteriorTypes85.common_row G tri wa,eq]

/-- Three copies of a full row give a second full triple. Four copies
save enough by switching when at most three exterior edges miss the row. -/
theorem at_most_two (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (P : Finset V) (five : P.card=5) (off : edgesOn G (exterior G a\P)≤3) :
    (fiber G (N G a) (exterior G a) P).card≤2 := by
  classical
  by_contra! large
  let A := N G a
  let B := exterior G a
  let R := fiber G A B P
  change 2<R.card at large
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<R.card by omega)
  obtain ⟨wa,row⟩ := mem_filter.mp wm
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have diff : N G a≠N G w := fun h => G.loopless.irrefl w ((G.mem_neighborFinset _ _).mp (h ▸ wa : w∈N G w))
  have dw := F.degreeA w wa
  change mask G B w=P at row
  change G.degree w=3+(mask G B w).card at dw
  rw [row,five] at dw
  by_cases eq : R.card=3
  · have tw := exact_class G sat.prop wa
    change twins G w=fiber G A B (mask G B w) at tw
    rw [row] at tw
    exact bad (TwoFullTriples85.cut G sat order mass cap many diff deg dw three (tw ▸ eq))
  have pb : P⊆B := row ▸ inter_subset_right
  have ip : Independent G P := fun x hx y hy => neighbor_independent G sat.prop w x y
    (mem_inter.mp (row.symm ▸ hx : x∈mask G B w)).1 (mem_inter.mp (row.symm ▸ hy : y∈mask G B w)).1
  obtain ⟨c,cost⟩ := ExteriorRowMove85.move G F cap (fun i hi j hj => neighbor_independent G sat.prop a i j hi hj) P pb ip five
  have hi := sum_le_sum (s:=P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,five] at hi
  change lossOn G univ c+2*edgesOn G B+4*R.card≤2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) at cost
  change edgesOn G B=22 at m
  change edgesOn G (B\P)≤3 at off
  exact bad ⟨c,by omega⟩

#print axioms exact_class
#print axioms at_most_two
end Erdos23AdjacentNine.FullRowCopies22
