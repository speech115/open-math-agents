import AdjacentHighCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorSpectrum22
open FiveTotals16 (edgesOn)
open ExteriorBalance22 (shortfall)
open private mask FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The degree sum is 44. The total positive excess over four must
therefore equal the shortfall. For shortfall at most two, the only
exceptional degrees are 2, 3, 5 and 6, with their counts fixed by the
two weighted identities. -/
theorem counts (B : Finset V) (bc : B.card=11) (mass : edgesOn G B=22)
    (small : shortfall G B≤2) :
    let d := fun x => (mask G B x).card
    let n := fun j => (B.filter fun x => d x=j).card
    (∀ x∈B,2≤d x ∧ d x≤6) ∧ n 3+2*n 2=shortfall G B ∧ n 5+2*n 6=shortfall G B := by
  classical
  let d := fun x => (mask G B x).card
  let low := shortfall G B
  let excess := ∑ x∈B,(d x-4)
  have vol := FiveHighParts.induced_volume G B
  change (∑ x∈B,d x)=2*edgesOn G B at vol
  rw [mass] at vol
  have eq := sum_congr (s₁:=B) rfl (fun x (_ : x∈B) =>
    show d x+(4-d x)=4+(d x-4) by omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,bc,vol] at eq
  change 2*22+low=11*4+excess at eq
  have balance : excess=low := by omega
  change low≤2 at small
  have range (x) (xm : x∈B) : 2≤d x ∧ d x≤6 := by
    have l := single_le_sum (f:=fun j => 4-d j) (fun _ _ => Nat.zero_le _) xm
    have h := single_le_sum (f:=fun j => d j-4) (fun _ _ => Nat.zero_le _) xm
    change 4-d x≤low at l
    change d x-4≤excess at h
    omega
  have lo := sum_congr (s₁:=B) rfl (fun x (xm : x∈B) => show
    (if d x=3 then 1 else 0)+((if d x=2 then 1 else 0)+(if d x=2 then 1 else 0))=4-d x by
      have := range x xm; split <;> split <;> omega)
  have hi := sum_congr (s₁:=B) rfl (fun x (xm : x∈B) => show
    (if d x=5 then 1 else 0)+((if d x=6 then 1 else 0)+(if d x=6 then 1 else 0))=d x-4 by
      have := range x xm; split <;> split <;> omega)
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at lo hi
  change _=low at lo
  change _=excess at hi
  exact ⟨range,by simpa only [two_mul] using lo,by simpa only [two_mul] using hi.trans balance⟩

#print axioms counts
end Erdos23AdjacentNine.ExteriorSpectrum22
