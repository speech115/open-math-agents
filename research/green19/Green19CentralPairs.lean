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

private def place (left right : ℕ → ℕ) (accept : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, m, d => accept m d
  | n+1, i, slack, m, d =>
    let take := fun x => allowed x m d &&
      place left right accept n (i+1) slack (m ||| 2^x) (d ||| 2^(2*x))
    take (left i) || take (right i) || (0 < slack && place left right accept n (i+1) (slack-1) m d)

private theorem place_of_cover {red : ℕ → Prop} (hf : NoThree red)
    (left right : ℕ → ℕ) (accept : ℕ → ℕ → Bool)
    (hacc : ∀ m d, (∀ j, m.testBit j = true → red j) →
      (∀ j, d.testBit j = true → ∃ y, j = 2*y ∧ red y) → accept m d = true)
    (n i slack m d : ℕ) (holes : Finset ℕ)
    (hm : ∀ j, m.testBit j = true → red j)
    (hd : ∀ j, d.testBit j = true → ∃ y, j = 2*y ∧ red y)
    (hh : holes.card ≤ slack)
    (hc : ∀ j, i ≤ j → j < i+n → j ∉ holes → red (left j) ∨ red (right j)) :
    place left right accept n i slack m d = true := by
  induction n generalizing i slack m d holes with
  | zero => exact hacc m d hm hd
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
            place left right accept n (i+1) slack (m ||| 2^x) (d ||| 2^(2*x))) = true := by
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

private theorem split_search {left right : ℕ → ℕ} {accept : ℕ → ℕ → Bool} {n i g m d : ℕ}
    (hl : allowed (left i) m d = true →
      place left right accept n (i+1) g (m ||| 2^(left i)) (d ||| 2^(2*(left i))) = false)
    (hr : allowed (right i) m d = true →
      place left right accept n (i+1) g (m ||| 2^(right i)) (d ||| 2^(2*(right i))) = false)
    (hg : 0 < g → place left right accept n (i+1) (g-1) m d = false) :
    place left right accept (n+1) i g m d = false := by
  rw [place]
  simpa only [Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq] using
    (show ((_ → _) ∧ (_ → _)) ∧ (_ → _) from ⟨⟨hl,hr⟩,hg⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem blocked {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 5) :
    place (fun i => 18-i) (fun i => 18+2*a+i) (fun _ _ => true) 19 0 (minimumGaps a - 1) 0 0 = false := by
  interval_cases a <;> apply split_search <;> intro <;> apply split_search <;> intro <;>
    apply split_search <;> intro <;> first | contradiction | decide +kernel

theorem central_paired_gaps {red : ℕ → Prop} [DecidablePred red] (hf : NoThree red)
    {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 5) : minimumGaps a ≤ (gaps red a).card := by
  by_contra! h
  have ok := place_of_cover hf (fun i => 18-i) (fun i => 18+2*a+i) (fun _ _ => true) (by intros; rfl) 19 0 (minimumGaps a - 1) 0 0 (gaps red a)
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

/-- Candidate blue progressions on a line with midpoint 72. The second half
of each list reflects the first half across that midpoint. -/
def candidates (a : ℕ) : List (ℕ × ℕ) :=
  if a = 5 then [(25,1),(31,1),(101,1),(95,1)]
  else [(23,3),(23,1),(29,1),(10,2),(11,2),(67,3),(103,1),(97,1),(98,2),(97,2)]

private def uncovered (a marks doubled : ℕ) : Bool :=
  (candidates a).all fun (s,d) =>
    (List.range 19).any fun j => allowed (s+j*d) marks doubled

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem no_uncovered {a : ℕ} (ha : 5 ≤ a) (hb : a ≤ 6) :
    place (fun i => 72-(a+i)) (fun i => 72+(a+i)) (uncovered a) 19 0 4 0 0 = false := by
  interval_cases a <;> apply split_search <;> intro <;> apply split_search <;> intro <;>
    apply split_search <;> intro <;> first | contradiction | decide +kernel

/-- With at most four double gaps, either of the two windows forces an
entire unmarked progression from the short, explicitly listed menu. -/
theorem four_gaps_force_run {red : ℕ → Prop} [DecidablePred red] (hf : NoThree red)
    {a : ℕ} (ha : 5 ≤ a) (hb : a ≤ 6)
    (hh : ((Finset.range 19).filter (fun i => ¬ red (72-(a+i)) ∧ ¬ red (72+(a+i)))).card ≤ 4) :
    ∃ p ∈ candidates a, ∀ j < 19, ¬ red (p.1+j*p.2) := by
  by_contra! h
  have hacc : ∀ m d, (∀ j, m.testBit j = true → red j) →
      (∀ j, d.testBit j = true → ∃ y, j = 2*y ∧ red y) → uncovered a m d = true := by
    intro m d hm hd
    apply List.all_eq_true.mpr
    intro ⟨s,k⟩ hp
    obtain ⟨j,hj,hr⟩ := h (s,k) hp
    exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,allowed_of_free hf hr hm hd⟩
  have yes := place_of_cover hf (fun i => 72-(a+i)) (fun i => 72+(a+i)) (uncovered a)
    hacc 19 0 4 0 0 _ (by simp) (by simp) hh (by
      intro j _ hj hn
      by_contra! hnone
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnone⟩))
  rw [no_uncovered ha hb] at yes
  contradiction

/-- Translation and dilation transfer the same certificate to any arithmetic
progression. In particular, the inspected points need not be consecutive. -/
theorem affine_four_gaps_force_run {red : ℕ → Prop} [DecidablePred red] (hf : NoThree red)
    (base step : ℕ) (hs : 0 < step) {a : ℕ} (ha : 5 ≤ a) (hb : a ≤ 6)
    (hh : ((Finset.range 19).filter (fun i =>
      ¬ red (base+(72-(a+i))*step) ∧ ¬ red (base+(72+(a+i))*step))).card ≤ 4) :
    ∃ p ∈ candidates a, ∀ j < 19, ¬ red (base+(p.1+j*p.2)*step) := by
  let localRed := fun x : ℕ => red (base+x*step)
  have h : NoThree localRed := by
    intro x y z hx hy hz hxy he
    apply hf (base+x*step) (base+y*step) (base+z*step) hx hy hz
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy hs) base
    · have eq := congrArg (fun n : ℕ => n*step) he
      simp only [Nat.add_mul,Nat.mul_assoc] at eq
      omega
  exact four_gaps_force_run (red := localRed) h ha hb hh

/-- The project's forbidden-progression conclusion on the original board.
At radius five the forced blue progression has step one; at radius six its
step is at most three. -/
theorem board349_four_gaps (r : Fin 349 → Bool) {a : ℕ} (ha : 5 ≤ a) (hb : a ≤ 6)
    (hh : ((Finset.range 19).filter (fun i => r (Fin.ofNat 349 (174-(a+i))) = false ∧
      r (Fin.ofNat 349 (174+(a+i))) = false)).card ≤ 4) :
    ∃ (b : Bool) (s d : Fin 349), 0 < d.val ∧
      s.val + (if b then 2 else 18)*d.val < 349 ∧
      (b = false → d.val ≤ (if a = 5 then 1 else 3)) ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) →
        r (Fin.ofNat 349 (s.val+t.val*d.val)) = b := by
  let red := fun j : ℕ => 102+j < 349 ∧ r (Fin.ofNat 349 (102+j)) = true
  by_contra hn
  have hf : NoThree red := by
    intro x y z hx hy hz hxy he
    have h1 : 102+x+(y-x) = 102+y := by omega
    have h2 : 102+x+2*(y-x) = 102+z := by omega
    apply hn
    refine ⟨true,⟨102+x,hx.1⟩,⟨y-x,by have := hy.1; omega⟩,by dsimp; omega,?_,by simp,?_⟩
    · exact h2 ▸ hz.1
    · intro t ht
      change r (Fin.ofNat 349 (102+x+t.val*(y-x))) = true
      have ht' : t.val ≤ 2 := ht
      have ht'' : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      rcases ht'' with ht | ht | ht
      · simpa [ht] using hx.2
      · simpa [ht,h1] using hy.2
      · simpa [ht,h2] using hz.2
  have hsmall : ((Finset.range 19).filter
      (fun i => ¬ red (72-(a+i)) ∧ ¬ red (72+(a+i)))).card ≤ 4 := by
    apply le_trans (Finset.card_le_card ?_) hh
    intro i hi
    obtain ⟨hm,hl,hr⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hm
    have el : 102+(72-(a+i)) = 174-(a+i) := by omega
    have er : 102+(72+(a+i)) = 174+(a+i) := by omega
    exact Finset.mem_filter.mpr ⟨hm,by simpa [red,el,show 174-(a+i)<349 by omega] using hl,
      by simpa [red,er,show 174+(a+i)<349 by omega] using hr⟩
  obtain ⟨p,hp,blue⟩ := four_gaps_force_run hf ha hb hsmall
  have shape : ∀ p ∈ candidates a, 0 < p.2 ∧ p.2 ≤ (if a = 5 then 1 else 3) ∧
      102+p.1+18*p.2 < 349 := by interval_cases a <;> decide +kernel
  obtain ⟨hd,hd',hend⟩ := shape p hp
  apply hn
  refine ⟨false,⟨102+p.1,by omega⟩,⟨p.2,by omega⟩,hd,hend,fun _ => hd',?_⟩
  intro t _
  have ht := t.isLt
  have limit : 102+(p.1+t.val*p.2) < 349 := by
    have hmul := Nat.mul_le_mul_right p.2 (show t.val ≤ 18 by omega)
    omega
  change r (Fin.ofNat 349 (102+p.1+t.val*p.2)) = false
  simpa [red,limit,Nat.add_assoc] using blue t.val ht

/-- Red sites of the 348-site lower-bound witness in the project's merged
reduction Green14.W_3_19.R1 (PR 2262); the extra site 348 is blue. -/
private def redMask : ℕ :=
  0x200041000204014c8000840020002400100202090001000840004ca00010002080811004004208440000810

def endpointColor (i : ℕ) : Bool := redMask.testBit i

private def blueMask : ℕ := (2^349-1) ^^^ redMask

private def starts (mask d : ℕ) : ℕ → ℕ
  | 0 => mask
  | n+1 => starts mask d n &&& (mask >>> ((n+1)*d))

private theorem marked_start {m d s n : ℕ} (h : ∀ j ≤ n, m.testBit (s+j*d) = true) :
    (starts m d n).testBit s = true := by
  induction n with
  | zero => simpa [starts] using h 0 le_rfl
  | succ n ih =>
    simp only [starts,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    exact ⟨ih (fun j hj => h j (by omega)),by simpa [Nat.add_comm] using h (n+1) le_rfl⟩

/-- On this 349-site board the unique forbidden progression starts at 6
and ends at 348. In particular a certificate using only steps below 19
cannot prove the unrestricted upper bound. All indices are zero-based. -/
theorem endpoint_only_progression {b : Bool} {s d : ℕ} (hd : 0 < d)
    (hend : s+(if b then 2 else 18)*d < 349) :
    (∀ j ≤ (if b then 2 else 18), endpointColor (s+j*d) = b) ↔
      b = false ∧ s = 6 ∧ d = 19 := by
  constructor
  · intro h
    cases b with
    | true =>
      have hc : ∀ k : Fin 175, 0 < k.val → starts redMask k.val 2 = 0 := by decide +kernel
      obtain hz := hc ⟨d,by simp at hend; omega⟩ hd
      have hit := marked_start (m := redMask) (n := 2) h
      simp [hz] at hit
    | false =>
      change s+18*d < 349 at hend
      have hc : ∀ k : Fin 20, 0 < k.val →
          starts blueMask k.val 18 = (if k.val = 19 then 2^6 else 0) := by decide +kernel
      have hz := hc ⟨d,by omega⟩ hd
      change starts blueMask d 18 = (if d = 19 then 2^6 else 0) at hz
      have hit : (starts blueMask d 18).testBit s = true := by
        apply marked_start
        intro j hj
        have hmul := Nat.mul_le_mul_right d hj
        have hj' : s+j*d < 349 := by omega
        have hf : redMask.testBit (s+j*d) = false := h j hj
        rw [blueMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hj',hf]
        rfl
      by_cases he : d = 19
      · rw [hz,if_pos he,Nat.testBit_two_pow] at hit
        exact ⟨rfl,(of_decide_eq_true hit).symm,he⟩
      · simp [hz,he] at hit
  · rintro ⟨rfl,rfl,rfl⟩ j hj
    change j ≤ 18 at hj
    interval_cases j <;> decide +kernel

#print axioms endpoint_only_progression
#print axioms affine_four_gaps_force_run
#print axioms board349_four_gaps
#print axioms four_gaps_force_run
#print axioms board349_central_red_three
#print axioms central_paired_gaps_sharp
#print axioms central_paired_gaps
end Green19CentralPairs
