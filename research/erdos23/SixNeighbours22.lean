import ShortfallBudget22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixNeighbours22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At total shortfall at most two, six exterior neighbours consume
all twenty-two edges. The complementary five vertices are independent
and contain the centre, which sees all six vertices across the partition. -/
theorem cut (tri : G.CliqueFree 3) {A B : Finset V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (dom : SingleContact23.Dominates G A B)
    (mass : edgesOn G B=22) (small : ExteriorBalance22.shortfall G B≤2)
    {v} (vb : v∈B) (six : (mask G B v).card=6) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  let Y := mask G B v
  let X := B\Y
  have yb : Y⊆B := inter_subset_right
  have iy : Independent G Y := fun i im j jm => neighbor_independent G tri v i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have vol := FiveSets23.independent_volume G B Y yb iy
  have n := ShortfallBudget22.lower G yb
  change Y.card=6 at six
  have zero : edgesOn G X=0 := by change edgesOn G (B\Y)=0; omega
  have five : X.card=5 := by rw [show X=B\Y from rfl,card_sdiff_of_subset yb,F.sizeB,six]
  have vx : v∈X := mem_sdiff.mpr ⟨vb,fun m => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  exact ExteriorBalance22.covered G F cap ia dom tri mass (sdiff_union_of_subset yb) disjoint_sdiff_self_left
    (ShortfallBudget22.independent_of_zero G zero) iy five six vx rfl

#print axioms cut
end Erdos23AdjacentNine.SixNeighbours22
