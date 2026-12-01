import ResidualPairData

/-! Restoring the two incident edges increases the internal loss of any fixed
cut by at most four ordered pairs. This applies to every cut in a family. -/
namespace Erdos23DegreeTwo
open Finset TriangleFreeNeighborhoodCut Erdos23Isolated

private def within {n : ℕ} (w : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  (∑ i ∈ S, ∑ j ∈ S, w i j) + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, w i j

private theorem within_mono {n : ℕ} {w u : Fin n → Fin n → ℕ}
    (le : ∀ i j, w i j ≤ u i j) (S : Finset (Fin n)) : within w S ≤ within u S := by
  have sq (T : Finset (Fin n)) : (∑ i ∈ T, ∑ j ∈ T, w i j) ≤ ∑ i ∈ T, ∑ j ∈ T, u i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => le i j
  exact Nat.add_le_add (sq S) (sq Sᶜ)

private theorem within_add {n : ℕ} (w u : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    within (fun i j => w i j + u i j) S = within w S + within u S := by
  simp only [within,sum_add_distrib]
  omega

private def unit {n : ℕ} (a b i j : Fin n) : ℕ :=
  if i=a then (if j=b then 1 else 0) else 0

private theorem within_unit {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    within (unit a b) S ≤ 1 := by
  have square (T : Finset (Fin n)) :
      (∑ i ∈ T, ∑ j ∈ T, unit a b i j) = if a ∈ T then (if b ∈ T then 1 else 0) else 0 := by
    simp [unit,Finset.sum_ite_irrel]
  unfold within
  rw [square,square]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb]

theorem pair_loss (t : Fin 418) (a b : Fin 10) (S : Finset (Fin 11)) :
    modelLoss (pairAdj t a b) S ≤ modelLoss (isoAdj t) S + 4 := by
  let z := Fin.last 10
  let x := a.castSucc
  let y := b.castSucc
  have pt (i j : Fin 11) : (pairAdj t a b i j).toNat ≤
      (isoAdj t i j).toNat + unit z x i j + unit z y i j + unit x z i j + unit y z i j := by
    by_cases h : isoAdj t i j = true
    · simp [pairAdj,h]
      omega
    · have f : isoAdj t i j = false := by simpa using h
      simp only [pairAdj,f,Bool.false_or,Bool.toNat_false,Nat.zero_add]
      change (decide ((i=z ∧ (j=x ∨ j=y)) ∨ (j=z ∧ (i=x ∨ i=y)))).toNat ≤ _
      by_cases p : (i=z ∧ (j=x ∨ j=y)) ∨ (j=z ∧ (i=x ∨ i=y))
      · simp only [p,decide_true,Bool.toNat_true]
        rcases p with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> simp [unit] <;> omega
      · simp [p]
  have result := within_mono pt S
  simp only [within_add] at result
  have zx := within_unit S z x
  have zy := within_unit S z y
  have xz := within_unit S x z
  have yz := within_unit S y z
  change within (fun i j => (pairAdj t a b i j).toNat) S ≤ within (fun i j => (isoAdj t i j).toNat) S + 4
  omega

#print axioms pair_loss
end Erdos23DegreeTwo
