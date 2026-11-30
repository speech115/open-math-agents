import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

namespace Green19CentralPairs

/-- A marked set with no nonconstant three-term arithmetic progression. -/
def NoThree (red : ℕ → Prop) : Prop :=
  ∀ x y z, red x → red y → red z → x < y → x + z = 2*y → False

/-- The 19 pairs, translated so the outermost left site is zero. -/
def gaps (red : ℕ → Prop) [DecidablePred red] (a : ℕ) : Finset ℕ :=
  (Finset.range 19).filter fun i => ¬ red (18-i) ∧ ¬ red (18+2*a+i)

private def allowed (x marks doubled : ℕ) : Bool :=
  marks.testBit x || decide (((marks <<< x) &&& doubled) = 0)

/-- Each overlap at bit k witnesses x + old = k = 2*mid. -/
private theorem allowed_of_free {red : ℕ → Prop} (hf : NoThree red)
    {x m d : ℕ} (hx : red x) (hm : ∀ j, m.testBit j = true → red j)
    (hd : ∀ j, d.testBit j = true → ∃ y, j = 2*y ∧ red y) : allowed x m d = true := by
  by_cases has : m.testBit x = true
  · simp [allowed,has]
  have eqz : ((m <<< x) &&& d) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_contra! h
    have ⟨hk,hold,hmid⟩ : x ≤ k ∧ m.testBit (k-x) = true ∧ d.testBit k = true := by
      simpa [and_assoc] using h
    obtain ⟨y,hy,hry⟩ := hd k hmid
    have hne : k-x ≠ x := fun he => has (he ▸ hold)
    by_cases hxy : x < y
    · exact hf x y (k-x) hx hry (hm _ hold) hxy (by omega)
    · exact hf (k-x) y x (hm _ hold) hry hx (by omega) (by omega)
  simp [allowed,eqz]

private def place (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, i, slack, m, d =>
    let take := fun x => allowed x m d &&
      place a n (i+1) slack (m ||| 2^x) (d ||| 2^(2*x))
    take (18-i) || take (18+2*a+i) || (0 < slack && place a n (i+1) (slack-1) m d)

private theorem place_of_cover {red : ℕ → Prop} (hf : NoThree red)
    (a n i slack m d : ℕ) (holes : Finset ℕ)
    (hm : ∀ j, m.testBit j = true → red j)
    (hd : ∀ j, d.testBit j = true → ∃ y, j = 2*y ∧ red y)
    (hh : holes.card ≤ slack)
    (hc : ∀ j, i ≤ j → j < i+n → j ∉ holes → red (18-j) ∨ red (18+2*a+j)) :
    place a n i slack m d = true := by
  induction n generalizing i slack m d holes with
  | zero => rfl
  | succ n ih =>
    have rest (j : ℕ) (h1 : i+1 ≤ j) (h2 : j < i+1+n) := hc j (by omega) (by omega)
    by_cases hi : i ∈ holes
    · have hpos := Finset.card_pos.mpr ⟨i,hi⟩
      have recur := ih (i+1) (slack-1) m d (holes.erase i) hm hd
        (by rw [Finset.card_erase_of_mem hi]; omega)
        (fun j h1 h2 hj => rest j h1 h2 (fun h => hj (Finset.mem_erase.mpr ⟨by omega,h⟩)))
      simp [place,show 0 < slack by omega,recur]
    · have step {x : ℕ} (hx : red x) :
          (allowed x m d &&
            place a n (i+1) slack (m ||| 2^x) (d ||| 2^(2*x))) = true := by
        apply Bool.and_eq_true_iff.mpr
        refine ⟨allowed_of_free hf hx hm hd,ih _ _ _ _ holes ?_ ?_ hh rest⟩
        · intro j hj
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
          rcases hj with h | rfl
          · exact hm _ h
          · exact hx
        · intro j hj
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
          rcases hj with h | rfl
          · exact hd _ h
          · exact ⟨x,rfl,hx⟩
      rcases hc i le_rfl (by omega) hi with hl | hr
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (step hl))))
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (step hr))))

/-- Exact minimum number of unmarked pairs at distances a through a+18
for an arbitrary three-progression-free set, for inner radii 1 through 5. -/
def minimumGaps (a : ℕ) : ℕ := if a = 1 then 6 else if a ≤ 4 then 5 else 4

private theorem split_search {a n i g m d : ℕ}
    (hl : allowed (18-i) m d = true →
      place a n (i+1) g (m ||| 2^(18-i)) (d ||| 2^(2*(18-i))) = false)
    (hr : allowed (18+2*a+i) m d = true →
      place a n (i+1) g (m ||| 2^(18+2*a+i)) (d ||| 2^(2*(18+2*a+i))) = false)
    (hg : 0 < g → place a n (i+1) (g-1) m d = false) :
    place a (n+1) i g m d = false := by
  rw [place]
  simpa only [Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq] using
    (show ((_ → _) ∧ (_ → _)) ∧ (_ → _) from ⟨⟨hl,hr⟩,hg⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem blocked {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 5) :
    place a 19 0 (minimumGaps a - 1) 0 0 = false := by
  interval_cases a <;> apply split_search <;> intro <;> apply split_search <;> intro <;>
    apply split_search <;> intro <;> first | contradiction | decide +kernel

theorem central_paired_gaps {red : ℕ → Prop} [DecidablePred red] (hf : NoThree red)
    {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 5) : minimumGaps a ≤ (gaps red a).card := by
  by_contra! h
  have ok := place_of_cover hf a 19 0 (minimumGaps a - 1) 0 0 (gaps red a)
    (by simp) (by simp) (by omega) (by
      intro j _ hj hn
      by_contra! hnone
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnone⟩))
  rw [blocked ha hb] at ok
  contradiction

/-- A sharpness witness for each distance, also showing what the absence of
a red three-term progression alone can imply. -/
theorem central_paired_gaps_sharp (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 5) :
    ∃ S : Finset ℕ, NoThree (· ∈ S) ∧ (gaps (· ∈ S) a).card = minimumGaps a := by
  have mk (S : Finset ℕ)
      (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → x+z ≠ 2*y) : NoThree (· ∈ S) :=
    fun x y z hx hy hz hxy => hf x hx y hy z hz hxy
  interval_cases a
  · refine ⟨{2,7,8,11,13,16,17,28,29,34,35,37,38},mk _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{1,4,8,10,13,14,17,28,29,31,35,37,38,40},mk _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{1,3,4,9,10,12,18,25,28,29,34,36,37,42},mk _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{6,8,9,14,15,17,18,31,32,34,39,40,42,43},mk _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{5,6,8,9,14,15,17,18,33,34,36,42,43,45,46},mk _ ?_,?_⟩ <;> decide +kernel

/-- On the project's 349-site board, a smaller count already forces a red
three-term progression. The outermost inspected site is at most 23 steps
from the midpoint. -/
theorem board349_central_red_three (r : Fin 349 → Bool) {a : ℕ}
    (ha : 1 ≤ a) (hb : a ≤ 5)
    (hsmall : ((Finset.range 19).filter (fun i =>
      r (Fin.ofNat 349 (174-(a+i))) = false ∧
      r (Fin.ofNat 349 (174+(a+i))) = false)).card < minimumGaps a) :
    ∃ x d : ℕ, 0 < d ∧ x+2*d < 349 ∧ r (Fin.ofNat 349 x) = true ∧
      r (Fin.ofNat 349 (x+d)) = true ∧ r (Fin.ofNat 349 (x+2*d)) = true := by
  let base := 174-(a+18)
  let red := fun j : ℕ => base+j < 349 ∧ r (Fin.ofNat 349 (base+j)) = true
  by_contra hnone
  have hf : NoThree red := by
    intro x y z hx hy hz hxy he
    have h1 : base+x+(y-x) = base+y := by omega
    have h2 : base+x+2*(y-x) = base+z := by omega
    exact hnone ⟨base+x,y-x,by omega,h2 ▸ hz.1,hx.2,h1 ▸ hy.2,h2 ▸ hz.2⟩
  have bound := central_paired_gaps hf ha hb
  have le : (gaps red a).card ≤ ((Finset.range 19).filter (fun i =>
      r (Fin.ofNat 349 (174-(a+i))) = false ∧
      r (Fin.ofNat 349 (174+(a+i))) = false)).card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hm,hl,hr⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hm
    have el : base+(18-j) = 174-(a+j) := by dsimp [base]; omega
    have er : base+(18+2*a+j) = 174+(a+j) := by dsimp [base]; omega
    exact Finset.mem_filter.mpr ⟨hm,by simpa [red,el,show 174-(a+j)<349 by omega] using hl,
      by simpa [red,er,show 174+(a+j)<349 by omega] using hr⟩
  omega

#print axioms board349_central_red_three
#print axioms central_paired_gaps_sharp
#print axioms central_paired_gaps
end Green19CentralPairs
