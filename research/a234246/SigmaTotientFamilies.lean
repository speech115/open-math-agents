import OMAReductions.R_OeisA234246_conjecture_4_R1

/-! Explicit witnesses for Sun's divisor-sum and totient square conjecture. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace SigmaTotientFamilies

def HasWitness (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < n ∧ IsSquare (σ 1 k + (n-k).totient)

private theorem witness_of_square {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (h : IsSquare (σ 1 k + d.totient)) : HasWitness (k+d) :=
  ⟨k, hk, by omega, by simpa using h⟩

/-- Matching the constant term of the geometric sum gives an exact monomial. -/
theorem matched_sigma {c p d : ℕ} (hp : p.Prime) (hcop : c.Coprime p)
    (hm : σ 1 c = d.totient * (p-1)) (m : ℕ) :
    σ 1 (c*p^m) + d.totient = d.totient*p^(m+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right m),
    sigma_one_apply_prime_pow hp, hm]
  have hg := geom_sum_mul_add (p-1) (m+1)
  rw [Nat.sub_add_cancel hp.one_le] at hg
  calc
    _ = d.totient * ((∑ i ∈ Finset.range (m+1), p^i) * (p-1) + 1) := by ring
    _ = _ := by rw [hg]

theorem geometric_family {c p d e : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hp : p.Prime) (hcop : c.Coprime p) (hm : σ 1 c = d.totient * (p-1))
    (hs : IsSquare (d.totient*p^(e+1))) (t : ℕ) :
    HasWitness (c*p^(e+2*t)+d) := by
  apply witness_of_square (Nat.mul_pos hc (pow_pos hp.pos _)) hd
  rw [matched_sigma hp hcop hm, show e+2*t+1 = (e+1)+t+t by omega, pow_add, pow_add]
  obtain ⟨z, hz⟩ := hs
  refine ⟨z*p^t, ?_⟩
  calc
    _ = (d.totient*p^(e+1)) * p^t * p^t := by ring
    _ = _ := by rw [hz]; ring

/-- An independent quadratic family, with the free parameter any prime
coprime to b. The identity is r² + 4r²p(p-1) = (r(2p-1))². -/
theorem quadratic_family {c b p r : ℕ} (hc : 0 < c) (hb : 0 < b)
    (hp : p.Prime) (hcop : b.Coprime p) (hs : σ 1 c = r^2)
    (ht : b.totient = 4*r^2) : HasWitness (c+b*p^2) := by
  apply witness_of_square hc (Nat.mul_pos hb (pow_pos hp.pos _))
  rw [hs, Nat.totient_mul (hcop.pow_right 2), Nat.totient_prime_pow_succ hp 1, ht]
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  refine ⟨r*(2*v+1), ?_⟩
  rw [hv, Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

/-- The c=1 examples were previously checked by @BigBastid in desk note 573615. -/
theorem dyadic_one (d t : ℕ) (hd : d ∈ ([1,2] : List ℕ)) :
    HasWitness (2^(1+2*t)+d) := by
  have step {d : ℕ} (hd : 0 < d) (hφ : d.totient = 1) :=
    geometric_family (c := 1) (p := 2) (e := 1) (by decide) hd Nat.prime_two
      (by decide) (by simp [hφ]) (by rw [hφ]; exact ⟨2,rfl⟩) t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> simpa using step (by decide) (by decide)

theorem dyadic_three (d t : ℕ) (hd : d ∈ ([5,8,10,12] : List ℕ)) :
    HasWitness (3*2^(1+2*t)+d) := by
  have step {d : ℕ} (hd : 0 < d) (hφ : d.totient = 4) :=
    geometric_family (c := 3) (p := 2) (e := 1) (by decide) hd Nat.prime_two
      (by decide) (by rw [hφ]; decide) (by rw [hφ]; exact ⟨4,rfl⟩) t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact step (by decide) (by decide)

theorem quadratic_eight {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    HasWitness (1+8*p^2) := by
  have hc : (2^3).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hodd) |>.pow_left 3
  exact quadratic_family (r := 1) (by decide) (by decide) hp hc (by decide) (by decide)

#print axioms matched_sigma
#print axioms geometric_family
#print axioms quadratic_family
#print axioms dyadic_one
#print axioms dyadic_three
#print axioms quadratic_eight

open Finset

private def coefficients : Finset ℕ := {5,8,10,12}

private theorem coeff_spec {b : ℕ} (hb : b ∈ coefficients) :
    5 ≤ b ∧ b ≤ 12 ∧ b.totient = 4 := by
  simp only [coefficients, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> decide

private theorem primes_spec {p X : ℕ} (h : p ∈ X.primesLE \ Nat.primesLE 12) :
    12 < p ∧ p ≤ X ∧ p.Prime := by
  obtain ⟨hx, h12⟩ := mem_sdiff.mp h
  obtain ⟨hpX, hp⟩ := Nat.mem_primesLE.mp hx
  exact ⟨lt_of_not_ge (fun hle => h12 (Nat.mem_primesLE.mpr ⟨hle,hp⟩)), hpX, hp⟩

open scoped Classical

/-- Quantitative partial result in the open tail: each prime 12 < p ≤ X
gives four distinct inputs with the explicit witness k=1. -/
theorem count_tail (X : ℕ) :
    4*(X.primeCounting-5) ≤ ((Ioc 460 (1+12*X^2)).filter HasWitness).card := by
  classical
  let S := X.primesLE \ Nat.primesLE 12
  let f (v : ℕ × ℕ) := 1+v.1*v.2^2
  have hsize : X.primeCounting - 5 ≤ S.card := by
    have h := le_card_sdiff (Nat.primesLE 12) X.primesLE
    rwa [show (Nat.primesLE 12).card = 5 by decide, Nat.primesLE_card_eq_primeCounting] at h
  calc
    _ ≤ (coefficients ×ˢ S).card := by
      rw [card_product, show coefficients.card = 4 by decide]
      exact Nat.mul_le_mul_left _ hsize
    _ ≤ _ := by
      apply card_le_card_of_injOn f
      · rintro ⟨b,p⟩ h
        obtain ⟨hb,hs⟩ := mem_product.mp h
        obtain ⟨hb5,hb12,hφ⟩ := coeff_spec hb
        obtain ⟨hp12,hpX,hp⟩ := primes_spec hs
        apply mem_filter.mpr
        constructor
        · apply mem_Ioc.mpr
          dsimp [f]
          constructor
          · have h1 : 5*13^2 ≤ b*p^2 := by gcongr; omega
            omega
          · gcongr
        · have hc := (hp.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (by omega : 0 < b) (by omega : b < p))).symm
          exact quadratic_family (r := 1) (by decide) (by omega) hp hc (by decide) hφ
      · rintro ⟨b,p⟩ h ⟨b',q⟩ h' he
        obtain ⟨hb,hs⟩ := mem_product.mp h
        obtain ⟨hb',hs'⟩ := mem_product.mp h'
        obtain ⟨hp12,_,hp⟩ := primes_spec hs
        obtain ⟨_,_,hq⟩ := primes_spec hs'
        obtain ⟨hb5,hb12,_⟩ := coeff_spec hb'
        have heq : b*p^2 = b'*q^2 := Nat.add_left_cancel he
        have hd : p ∣ b'*q^2 := heq ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) b
        have hpq := (hp.dvd_mul.mp hd).resolve_left
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        have same : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpq)
        subst q
        have hpos : 0 < p^2 := pow_pos hp.pos _
        have : b = b' := Nat.eq_of_mul_eq_mul_right hpos heq
        simp [this]

#print axioms count_tail

/-- For square φ(b)=s², a fixed k=c can work at sufficiently large p in
the quadratic family only in the matching case 4σ(c)=s². -/
theorem quadratic_rigidity {c b p s : ℕ} (hp : p.Prime) (hcop : b.Coprime p)
    (ht : b.totient = s^2) (hlarge : 4 * σ 1 c + s^2 < s*(2*p-1))
    (hw : IsSquare (σ 1 c + (b*p^2).totient)) : 4 * σ 1 c = s^2 := by
  obtain ⟨z,hz⟩ := hw
  rw [Nat.totient_mul (hcop.pow_right 2), ht, Nat.totient_prime_pow_succ hp 1] at hz
  let y := s*(2*p-1)
  have he : (2*z)^2 + s^2 = y^2 + 4*σ 1 c := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    dsimp [y]
    rw [hv, Nat.succ_sub_one, Nat.succ_eq_add_one] at hz
    rw [hv, Nat.succ_eq_add_one, show 2*(v+1)-1 = 2*v+1 by omega]
    nlinarith only [hz]
  change 4*σ 1 c + s^2 < y at hlarge
  rcases lt_trichotomy (2*z) y with h | h | h
  · have h1 := Nat.mul_le_mul_right y (Nat.succ_le_of_lt h)
    have h2 := Nat.mul_le_mul_left (2*z) h.le
    nlinarith only [he,hlarge,h1,h2]
  · rw [h] at he
    omega
  · have h1 := Nat.mul_le_mul_right y (Nat.succ_le_of_lt h)
    have h2 := Nat.mul_le_mul_left (2*z) h.le
    nlinarith only [he,hlarge,h1,h2]

#print axioms quadratic_rigidity

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

/-- If n=cp+q with c,p distinct primes and q prime, the square to be
tested simplifies to n+c+p. This permits a search in one square parameter. -/
theorem semiprime_witness {c p q n t : ℕ} (hc : c.Prime) (hp : p.Prime)
    (hq : q.Prime) (hne : c ≠ p) (hn : c*p+q = n) (hs : n+c+p = t^2) :
    HasWitness n := by
  subst n
  apply witness_of_square (Nat.mul_pos hc.pos hp.pos) hq.pos
  refine ⟨t, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hc hp).mpr hne),
    sigma_prime hc, sigma_prime hp, Nat.totient_prime hq]
  have hqpos := hq.pos
  nlinarith [show q-1+1=q by omega]

#print axioms semiprime_witness

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The first input in H2 already requires going beyond the preceding
semiprime/prime recipe. Its ordinary witness is k=46 and the square is 400. -/
theorem first_tail_input : HasWitness 461 ∧
    ∀ c p q : ℕ, c.Prime → p.Prime → q.Prime → c ≤ p → c*p+q=461 →
      ¬ IsSquare (461+c+p) := by
  constructor
  · exact ⟨46, by decide, by decide, 20, by decide⟩
  · intro c p q hc hp hq hle hn
    have hc2 := hc.two_le
    have hc22 : c < 22 := by
      by_contra! hc'
      have hh : 22*22 ≤ c*p := Nat.mul_le_mul hc' (hc'.trans hle)
      omega
    have hp231 : p < 231 := by nlinarith [Nat.mul_le_mul_right p hc2]
    have key : ∀ i : Fin 22, ∀ j : Fin 231, i.val.Prime → j.val.Prime →
        (461-i.val*j.val).Prime → ¬ IsSquare (461+i.val+j.val) := by decide +kernel
    exact key ⟨c,hc22⟩ ⟨p,hp231⟩ hc hp (by change (461-c*p).Prime; rwa [show 461-c*p=q by omega])

#print axioms first_tail_input
end SigmaTotientFamilies
