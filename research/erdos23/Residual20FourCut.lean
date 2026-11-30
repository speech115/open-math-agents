import TriangleFreeNeighborhoodCut
import Residual22LowDegreeData

/-! Four cuts handle the 20-edge residual at index 2582 of the 20-edge
certificate. Their internal loss is 31 undirected edges in total, and any
independent attachment contributes at most four across the four cuts. -/
namespace Erdos23Residual20Four
open Finset TriangleFreeNeighborhoodCut

def adj (i j : Fin 11) : Bool := Erdos23Residual22.bitAdj 0x320916158e0893 i j

private def masks : Fin 4 → Nat := ![284,57,194,66]
def cuts (j : Fin 4) : Finset (Fin 11) := univ.filter (fun i => (masks j).testBit i.val)

theorem verified : CutCertificate adj cuts 4 10 17 := by decide +kernel

theorem total_internal : (∑ j, modelLoss adj (cuts j)) = 62 := by decide +kernel

open scoped Classical in
theorem cut_for_model {V : Type*} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : V) (degree : G.degree v = 10) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ f : Fin 11 ≃ R, (∀ i j, adj i j = true ↔ G.Adj (f i).val (f j).val) →
      ∃ c, loss G c ≤ 34 :=
  cut_of_certificate G tri v adj cuts 4 10 17 degree verified

#print axioms verified
#print axioms total_internal
#print axioms cut_for_model
end Erdos23Residual20Four
