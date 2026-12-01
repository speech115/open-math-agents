import Residual18SpokeData

/-! Each restored spoke contributes at most two ordered monochromatic pairs.
The number of missing spokes thus determines the budget needed on the base. -/
namespace Erdos23Spoke18
open Finset TriangleFreeNeighborhoodCut
open scoped Classical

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

private theorem spoke_loss (D : Fin 11 → Fin 11 → Bool) (a : Fin 10) (S : Finset (Fin 11)) :
    modelLoss (addSpoke D a) S ≤ modelLoss D S + 2 := by
  let z := Fin.last 10
  let x := a.castSucc
  have pt (i j : Fin 11) : (addSpoke D a i j).toNat ≤
      (D i j).toNat + unit z x i j + unit x z i j := by
    by_cases h : D i j = true
    · simp [addSpoke,h]
      omega
    · have no : D i j = false := by simpa using h
      simp only [addSpoke,no,Bool.false_or,Bool.toNat_false,Nat.zero_add]
      change (decide ((i=z ∧ j=x) ∨ (j=z ∧ i=x))).toNat ≤ _
      by_cases e : (i=z ∧ j=x) ∨ (j=z ∧ i=x)
      · simp only [e,decide_true,Bool.toNat_true]
        rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [unit]
      · simp [e]
  have h := within_mono pt S
  simp only [within_add] at h
  have zx := within_unit S z x
  have xz := within_unit S x z
  change within (fun i j => (addSpoke D a i j).toNat) S ≤ within (fun i j => (D i j).toNat) S + 2
  omega

theorem pair_comm (t : Fin 945) (a b : Fin 10) : pair t a b = pair t b a := by
  funext i j
  simp only [pair,addSpoke]
  ac_rfl

theorem finish_spokes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (v : V) (dv : G.degree v = 10)
    (t : Fin 945) (a b : Fin 10) (m : Fin 3) {n : ℕ}
    (cs : Fin n → Finset (Fin 11)) (k : ℕ)
    (ok : CutCertificate (stage t a b m) cs k 10 (15+m.val)) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ e : Fin 11 ≃ R, (∀ i j, pair t a b i j = true ↔ G.Adj (e i).val (e j).val) →
      ∃ c, loss G c ≤ 34 := by
  have below (i j : Fin 11) (h : stage t a b m i j = true) : pair t a b i j = true := by
    fin_cases m <;> simp_all [stage,pair,addSpoke]
  have gap (S : Finset (Fin 11)) :
      modelLoss (pair t a b) S ≤ modelLoss (stage t a b m) S + 2*(2-m.val) := by
    have one := spoke_loss (isolated t) a S
    have two := spoke_loss (addSpoke (isolated t) a) b S
    fin_cases m <;> simp [stage,pair] <;> omega
  have add := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => gap (cs j))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at add
  have cost := ok.2
  apply cut_of_subcertificate G tri v (stage t a b m) (pair t a b) cs k 10 (15+m.val) 17 dv ok below
  calc
    _ ≤ ((∑ j, modelLoss (stage t a b m) (cs j)) + 2*(10*k)) + n*(2*(2-m.val)) := by omega
    _ < n*(2*((15+m.val)+1)) + n*(2*(2-m.val)) := Nat.add_lt_add_right cost _
    _ = _ := by rw [← Nat.mul_add]; congr 1; have := m.isLt; omega

#print axioms finish_spokes
end Erdos23Spoke18
