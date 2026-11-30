import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace Green19PairedWindows

/-- No nonconstant three-term progression lies in these marked positions. -/
def Free (R : ℕ → Prop) : Prop :=
  ∀ a b c, R a → R b → R c → a < b → a+c = 2*b → False

private def fits (i : ℕ) (used : List ℕ) : Bool :=
  used.all fun a => used.all fun b => decide (a+i ≠ 2*b)

/-- Decide whether a prefix with two progression-free colours can be extended
through the remaining positions while skipping at most `gaps` positions. -/
private def canExtend (accept : List ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, l, r => accept l r
  | n+1, i, gaps, l, r =>
    (fits i l && canExtend accept n (i+1) gaps (i::l) r) ||
    (fits i r && canExtend accept n (i+1) gaps l (i::r)) ||
    (0 < gaps && canExtend accept n (i+1) (gaps-1) l r)

private theorem exclude_next {accept : List ℕ → List ℕ → Bool} {n i gaps : ℕ} {l r : List ℕ}
    (hl : fits i l = true → canExtend accept n (i+1) gaps (i::l) r = false)
    (hr : fits i r = true → canExtend accept n (i+1) gaps l (i::r) = false)
    (hg : 0 < gaps → canExtend accept n (i+1) (gaps-1) l r = false) :
    canExtend accept (n+1) i gaps l r = false := by
  rw [canExtend]
  simpa only [Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq] using
    (show ((fits i l = true → _) ∧ (fits i r = true → _)) ∧ (0 < gaps → _) from ⟨⟨hl,hr⟩,hg⟩)

private theorem fits_of_free {R : ℕ → Prop} (hR : Free R) {i : ℕ} (hi : R i)
    {l : List ℕ} (hl : ∀ x ∈ l, R x ∧ x < i) : fits i l = true := by
  simp only [fits,List.all_eq_true,decide_eq_true_eq]
  intro a ha b hb he
  exact hR a b i (hl a ha).1 (hl b hb).1 hi (by have := (hl a ha).2; omega) he

private theorem canExtend_of_cover {L R : ℕ → Prop} (hL : Free L) (hR : Free R)
    (accept : List ℕ → List ℕ → Bool)
    (hacc : ∀ ls rs, (∀ x ∈ ls, L x) → (∀ x ∈ rs, R x) → accept ls rs = true)
    (n i gaps : ℕ) (l r : List ℕ) (holes : Finset ℕ)
    (hl : ∀ x ∈ l, L x ∧ x < i) (hr : ∀ x ∈ r, R x ∧ x < i)
    (hh : holes.card ≤ gaps)
    (hc : ∀ j, i ≤ j → j < i+n → j ∉ holes → L j ∨ R j) :
    canExtend accept n i gaps l r = true := by
  induction n generalizing i gaps l r holes with
  | zero => exact hacc l r (fun x hx => (hl x hx).1) (fun x hx => (hr x hx).1)
  | succ n ih =>
    have lift {P : ℕ → Prop} {u : List ℕ} (hu : ∀ x ∈ u, P x ∧ x < i) :
        ∀ x ∈ u, P x ∧ x < i+1 := fun x hx => ⟨(hu x hx).1,by have := (hu x hx).2; omega⟩
    have cons {P : ℕ → Prop} {u : List ℕ} (hu : ∀ x ∈ u, P x ∧ x < i) (hi : P i) :
        ∀ x ∈ i::u, P x ∧ x < i+1 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨hi,by omega⟩
      · exact lift hu x h
    have hc' (j : ℕ) (h1 : i+1 ≤ j) (h2 : j < i+1+n) (hj : j ∉ holes) :=
      hc j (by omega) (by omega) hj
    by_cases hi : i ∈ holes
    · have hpos := Finset.card_pos.mpr ⟨i,hi⟩
      have hrec := ih (i+1) (gaps-1) l r (holes.erase i) (lift hl) (lift hr)
        (by rw [Finset.card_erase_of_mem hi]; omega)
        (fun j h1 h2 hj => hc' j h1 h2 (fun h => hj (Finset.mem_erase.mpr ⟨by omega,h⟩)))
      simp [canExtend,show 0 < gaps by omega,hrec]
    · rcases hc i le_rfl (by omega) hi with h | h
      · have hrec := ih (i+1) gaps (i::l) r holes (cons hl h) (lift hr) hh hc'
        simp [canExtend,fits_of_free hL h hl,hrec]
      · have hrec := ih (i+1) gaps l (i::r) holes (lift hl) (cons hr h) hh hc'
        simp [canExtend,fits_of_free hR h hr,hrec]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem nineteen_fails : canExtend (fun _ _ => true) 19 0 2 [] [] = false := by
  apply exclude_next <;> intro <;> apply exclude_next <;> intro <;> decide +kernel

/-- In any two independently 3-AP-free rows of length 19, at least three
indices are unmarked in both rows. -/
theorem three_common_gaps {L R : ℕ → Prop} [DecidablePred L] [DecidablePred R]
    (hL : Free L) (hR : Free R) :
    3 ≤ ((Finset.range 19).filter (fun i => ¬ L i ∧ ¬ R i)).card := by
  by_contra! h
  let holes := (Finset.range 19).filter (fun i => ¬ L i ∧ ¬ R i)
  have ht := canExtend_of_cover hL hR (fun _ _ => true) (by intros; rfl) 19 0 2 [] [] holes (by simp) (by simp)
    (show holes.card ≤ 2 by dsimp [holes]; omega) (by
      intro j _ hj hn
      by_contra! hnone
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnone⟩))
  simp [nineteen_fails] at ht

/-- Zero-based gap positions of a tight pair of 19-term windows. -/
def Tight (H : Finset ℕ) : Prop :=
  H = {8,10,11} ∨ H = {8,9,10} ∨ H = {4,9,14} ∨ H = {7,8,10}

instance (H : Finset ℕ) : Decidable (Tight H) := by unfold Tight; infer_instance

private theorem free_of_finset (S : Finset ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → a+c ≠ 2*b) : Free (· ∈ S) :=
  fun a b c ha hb hc hab => h a ha b hb c hc hab

/-- Each permitted gap triple actually occurs for two disjoint rows. -/
theorem realize_tight (H : Finset ℕ) (h : Tight H) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ Free (· ∈ L) ∧ Free (· ∈ R) ∧
      (Finset.range 19).filter (fun i => i ∉ L ∧ i ∉ R) = H := by
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨{0,3,4,7,9,12,13,16},{1,2,5,6,14,15,17,18},?_,free_of_finset _ ?_,
      free_of_finset _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{1,3,4,6,12,14,15,17},{0,2,5,7,11,13,16,18},?_,free_of_finset _ ?_,
      free_of_finset _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{2,3,5,6,12,13,15,16},{0,1,7,8,10,11,17,18},?_,free_of_finset _ ?_,
      free_of_finset _ ?_,?_⟩ <;> decide +kernel
  · refine ⟨{0,1,3,4,12,13,16,17},{2,5,6,9,11,14,15,18},?_,free_of_finset _ ?_,
      free_of_finset _ ?_,?_⟩ <;> decide +kernel

/-- The three common gaps are sharp even for disjoint rows. -/
theorem three_common_gaps_sharp :
    ∃ L R : Finset ℕ, Disjoint L R ∧ Free (· ∈ L) ∧ Free (· ∈ R) ∧
      ((Finset.range 19).filter (fun i => i ∉ L ∧ i ∉ R)).card = 3 := by
  obtain ⟨L,R,hd,hl,hr,h⟩ := realize_tight {8,10,11} (.inl rfl)
  exact ⟨L,R,hd,hl,hr,by rw [h]; decide⟩

private abbrev RowPair := Finset ℕ × Finset ℕ

-- These are the five disjoint colourings up to exchanging the two rows.
private def orientations : Finset RowPair :=
  let pairs : Finset RowPair := {
    ({0,3,4,7,9,12,13,16}, {1,2,5,6,14,15,17,18}),
    ({0,1,4,5,11,12,15,16}, {2,3,6,7,13,14,17,18}),
    ({2,3,5,6,12,13,15,16}, {0,1,7,8,10,11,17,18}),
    ({1,3,4,6,12,14,15,17}, {0,2,5,7,11,13,16,18}),
    ({0,1,3,4,12,13,16,17}, {2,5,6,9,11,14,15,18})}
  pairs ∪ pairs.image Prod.swap

private def rejectUnlisted (l r : List ℕ) : Bool :=
  decide ((l.toFinset,r.toFinset) ∉ orientations)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem listed_leaves : canExtend rejectUnlisted 19 0 3 [] [] = false := by
  apply exclude_next <;> intro <;> apply exclude_next <;> intro <;> decide +kernel

def commonGaps (L R : ℕ → Prop) [DecidablePred L] [DecidablePred R] (s : ℕ) : Finset ℕ :=
  (Finset.range 19).filter (fun j => ¬ L (s+j) ∧ ¬ R (s+j))

private theorem free_shift {P : ℕ → Prop} (h : Free P) (s : ℕ) : Free (fun i => P (s+i)) :=
  fun a b c ha hb hc hab he => h _ _ _ ha hb hc (by omega) (by omega)

private theorem contains_orientation {L R : ℕ → Prop} [DecidablePred L] [DecidablePred R]
    (hL : Free L) (hR : Free R) {s : ℕ} (hg : (commonGaps L R s).card ≤ 3) :
    ∃ p ∈ orientations, (∀ a ∈ p.1, L (s+a)) ∧ (∀ b ∈ p.2, R (s+b)) := by
  by_contra hn
  have ht := canExtend_of_cover (free_shift hL s) (free_shift hR s) rejectUnlisted
    (by
      intro ls rs hl hr
      apply decide_eq_true
      exact fun hm => hn ⟨_,hm,fun x hx => hl x (List.mem_toFinset.mp hx),
        fun x hx => hr x (List.mem_toFinset.mp hx)⟩)
    19 0 3 [] [] (commonGaps L R s) (by simp) (by simp) hg (by
      intro j _ hj h
      by_contra! hh
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩))
  rw [listed_leaves] at ht
  contradiction

private theorem orientation_gaps :
    ∀ p ∈ orientations,
      let H := (Finset.range 19).filter (fun i => i ∉ p.1 ∧ i ∉ p.2)
      H.card = 3 ∧ Tight H := by decide +kernel

/-- At most three common gaps force one of four exact subsets. This applies
even when some marked positions belong to both rows. -/
theorem classify_three {L R : ℕ → Prop} [DecidablePred L] [DecidablePred R]
    (hL : Free L) (hR : Free R) {s : ℕ} (hc : (commonGaps L R s).card ≤ 3) :
    Tight (commonGaps L R s) := by
  obtain ⟨p,hp,hl,hr⟩ := contains_orientation hL hR hc
  obtain ⟨hcard,ht⟩ := orientation_gaps p hp
  have hsub : commonGaps L R s ⊆ (Finset.range 19).filter (fun i => i ∉ p.1 ∧ i ∉ p.2) := by
    intro i hi
    obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,fun h => h₁ (hl i h),fun h => h₂ (hr i h)⟩
  have hlo := three_common_gaps (free_shift hL s) (free_shift hR s)
  change 3 ≤ (commonGaps L R s).card at hlo
  rwa [Finset.eq_of_subset_of_card_le hsub (hcard ▸ hlo)]

private def glue (A B : Finset ℕ) (d : ℕ) := A ∪ B.image (d + ·)

private def hasTriple (A : Finset ℕ) : Prop := ∃ a ∈ A, ∃ b ∈ A, a < b ∧ 2*b-a ∈ A

private instance (A : Finset ℕ) : Decidable (hasTriple A) := by unfold hasTriple; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem close_pairs_clash :
    ∀ d ∈ Finset.Icc 1 29, ∀ p ∈ orientations, ∀ q ∈ orientations,
      hasTriple (glue p.1 q.1 d) ∨ hasTriple (glue p.2 q.2 d) := by
  intro d hd
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
  interval_cases d <;> decide +kernel

private theorem excludes_glued_triple {P : ℕ → Prop} (hP : Free P) {A B : Finset ℕ} {s d : ℕ}
    (ha : ∀ a ∈ A, P (s+a)) (hb : ∀ b ∈ B, P (s+d+b)) : ¬ hasTriple (glue A B d) := by
  have hall (i : ℕ) (hi : i ∈ glue A B d) : P (s+i) := by
    rcases Finset.mem_union.mp hi with h | h
    · exact ha i h
    · obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp h
      simpa [Nat.add_assoc] using hb b hb'
  rintro ⟨a,ha',b,hb',hab,hc⟩
  exact hP _ _ _ (hall a ha') (hall b hb') (hall _ hc) (by omega) (by omega)

/-- Whenever each of two 19-site windows attains the minimum of three common
gaps, their starting positions differ by at least 30. -/
theorem tight_window_separation {L R : ℕ → Prop} [DecidablePred L] [DecidablePred R]
    (hL : Free L) (hR : Free R) {s d : ℕ} (hd : 0 < d)
    (hs : (commonGaps L R s).card ≤ 3) (ht : (commonGaps L R (s+d)).card ≤ 3) : 30 ≤ d := by
  by_contra! hh
  obtain ⟨p,hp,hpl,hpr⟩ := contains_orientation hL hR hs
  obtain ⟨q,hq,hql,hqr⟩ := contains_orientation hL hR ht
  exact (close_pairs_clash d (Finset.mem_Icc.mpr ⟨hd,by omega⟩) p hp q hq).elim
    (excludes_glued_triple hL hpl hql) (excludes_glued_triple hR hpr hqr)

private def leftRow (red : ℕ → Prop) (center offset d i : ℕ) : Prop :=
  i < 19 ∧ red (center-(offset+d*i))

private def rightRow (red : ℕ → Prop) (center offset d i : ℕ) : Prop := red (center+(offset+d*i))

private instance {red : ℕ → Prop} [DecidablePred red] (c a d : ℕ) :
    DecidablePred (leftRow red c a d) := fun i => by unfold leftRow; infer_instance

private instance {red : ℕ → Prop} [DecidablePred red] (c a d : ℕ) :
    DecidablePred (rightRow red c a d) := fun i => by unfold rightRow; infer_instance

private theorem reflected_rows_free {red : ℕ → Prop} (hred : Free red)
    (center offset d : ℕ) (hd : 0 < d) (hfloor : offset+18*d ≤ center) :
    Free (leftRow red center offset d) ∧ Free (rightRow red center offset d) := by
  let L := fun i : ℕ => i < 19 ∧ red (center-(offset+d*i))
  let R := fun i : ℕ => red (center+(offset+d*i))
  have hL : Free L := by
    rintro a b c ⟨ha,hra⟩ ⟨hb,hrb⟩ ⟨hc,hrc⟩ hab he
    have hbc : b < c := by omega
    have hlt := Nat.mul_lt_mul_of_pos_left hbc hd
    have hbnd (i : ℕ) (hi : i < 19) : offset+d*i ≤ center := by
      have := Nat.mul_le_mul_left d (show i ≤ 18 by omega)
      rw [Nat.mul_comm 18 d] at hfloor
      omega
    have heq : d*a+d*c = 2*(d*b) := by linear_combination d * he
    exact hred _ _ _ hrc hrb hra (by have := hbnd c hc; omega)
      (by have := hbnd c hc; have := hbnd a ha; have := hbnd b hb; omega)
  have hR : Free R := by
    intro a b c ha hb hc hab he
    apply hred _ _ _ ha hb hc
    · dsimp [R] at *
      have := Nat.mul_lt_mul_of_pos_left hab hd
      omega
    · dsimp [R] at *
      have heq : d*a+d*c = 2*(d*b) := by linear_combination d * he
      omega
  exact ⟨hL,hR⟩

private theorem reflected_gaps_eq {red : ℕ → Prop} [DecidablePred red] (c a d : ℕ) :
    commonGaps (leftRow red c a d) (rightRow red c a d) 0 =
      (Finset.range 19).filter (fun i => ¬ red (c-(a+d*i)) ∧ ¬ red (c+(a+d*i))) := by
  unfold commonGaps
  apply Finset.filter_congr
  intro i hi
  simp [leftRow,rightRow,Finset.mem_range.mp hi]

/-- On two reflected progressions of 19 sites, a coloring with no red
three-term progression has at least three pairs with two blue endpoints. -/
theorem reflected_blue_pairs {red : ℕ → Prop} [DecidablePred red] (hred : Free red)
    (center offset d : ℕ) (hd : 0 < d) (hfloor : offset+18*d ≤ center) :
    3 ≤ ((Finset.range 19).filter (fun i =>
      ¬ red (center-(offset+d*i)) ∧ ¬ red (center+(offset+d*i)))).card := by
  obtain ⟨hl,hr⟩ := reflected_rows_free hred center offset d hd hfloor
  rw [← reflected_gaps_eq]
  simpa [commonGaps] using three_common_gaps hl hr

private def coversRun (U V : Finset ℕ) (k : ℕ) : Prop :=
  ∀ j ∈ Finset.range 19, ∃ u ∈ U, ∃ v ∈ V, 2*u+v = k+j

private instance (U V : Finset ℕ) (k : ℕ) : Decidable (coversRun U V k) := by
  unfold coversRun
  infer_instance

-- Each orientation forces an entire run of extrapolated sites on one side.
private theorem extrapolated_run :
    ∀ p ∈ orientations, ∃ k ∈ Finset.range 11,
      coversRun p.1 p.2 k ∨ coversRun p.2 p.1 k := by decide +kernel

private theorem left_extrapolation {red : ℕ → Prop} (hred : Free red) {c a d u v : ℕ}
    (ha : 0 < a) (hb : 3*a+d*(2*u+v) ≤ c)
    (hleft : red (c-(a+d*u))) (hright : red (c+(a+d*v))) :
    ¬ red (c-(3*a+d*(2*u+v))) := by
  simp only [Nat.mul_add,Nat.mul_left_comm d 2] at hb ⊢
  intro h
  exact hred _ _ _ h hleft hright (by omega) (by omega)

private theorem right_extrapolation {red : ℕ → Prop} (hred : Free red) {c a d u v : ℕ}
    (ha : 0 < a) (hb : a+d*u ≤ c) (hleft : red (c-(a+d*u)))
    (hright : red (c+(a+d*v))) : ¬ red (c+(3*a+d*(2*v+u))) := by
  simp only [Nat.mul_add,Nat.mul_left_comm d 2]
  intro h
  exact hred _ _ _ hleft hright h (by omega) (by omega)

/-- A tight reflected window forces a blue progression of the same step in the
finite board when both extrapolation intervals fit. Positions are zero-based. -/
theorem tight_forces_blue_nineteen {red : ℕ → Prop} [DecidablePred red] (hred : Free red)
    {N c a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hlo : 3*a+28*d ≤ c) (hhi : c+(3*a+28*d) < N)
    (hg : ((Finset.range 19).filter (fun i => ¬ red (c-(a+d*i)) ∧ ¬ red (c+(a+d*i)))).card ≤ 3) :
    ∃ b : ℕ, b+18*d < N ∧ ∀ i < 19, ¬ red (b+d*i) := by
  obtain ⟨hL,hR⟩ := reflected_rows_free hred c a d hd (by omega)
  rw [← reflected_gaps_eq] at hg
  obtain ⟨p,hp,hl,hr⟩ := contains_orientation hL hR hg
  simp only [Nat.zero_add,leftRow,rightRow] at hl hr
  obtain ⟨k,hk,h | h⟩ := extrapolated_run p hp
  · have hk' := Finset.mem_range.mp hk
    have hkb := Nat.mul_le_mul_left d (show k+18 ≤ 28 by omega)
    rw [Nat.mul_add,Nat.mul_comm d 18,Nat.mul_comm d 28] at hkb
    refine ⟨c-(3*a+d*k+18*d),by omega,?_⟩
    intro i hi
    obtain ⟨u,hu,v,hv,he⟩ := h (18-i) (Finset.mem_range.mpr (by omega))
    have hx := congrArg (d * ·) he
    have he' : d*(18-i) + d*i = 18*d := by
      rw [← Nat.mul_add,show 18-i+i=18 by omega,Nat.mul_comm]
    rw [Nat.mul_add d k] at hx
    have hblue := left_extrapolation hred ha (show 3*a+d*(2*u+v) ≤ c by omega) (hl u hu).2 (hr v hv)
    convert hblue using 2
    omega
  · have hk' := Finset.mem_range.mp hk
    have hkb := Nat.mul_le_mul_left d (show k+18 ≤ 28 by omega)
    rw [Nat.mul_add,Nat.mul_comm d 18,Nat.mul_comm d 28] at hkb
    refine ⟨c+(3*a+d*k),by omega,?_⟩
    intro i hi
    obtain ⟨v,hv,u,hu,he⟩ := h i (Finset.mem_range.mpr hi)
    have hbu := Nat.mul_le_mul_left d (show u ≤ 18 by have := (hl u hu).1; omega)
    rw [Nat.mul_comm d 18] at hbu
    have hblue := right_extrapolation hred ha (show a+d*u ≤ c by omega) (hl u hu).2 (hr v hv)
    rw [he,Nat.mul_add] at hblue
    convert hblue using 2
    omega

/-- At the midpoint of the 349-site board, nine disjoint windows force
at least 27 pairs of blue sites among the first 171 positive distances. -/
theorem midpoint_twenty_seven {red : ℕ → Prop} [DecidablePred red] (hred : Free red) :
    27 ≤ ((Finset.range 171).filter (fun i =>
      ¬ red (174-(1+i)) ∧ ¬ red (174+(1+i)))).card := by
  let blue := fun i : ℕ => ¬ red (174-(1+i)) ∧ ¬ red (174+(1+i))
  have hw (n : ℕ) (hn : n < 9) :
      3 ≤ ∑ j ∈ Finset.range 19, (if blue (19*n+j) then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole]
    simpa [blue, Nat.add_assoc] using reflected_blue_pairs hred 174 (1+19*n) 1
      (by decide) (by omega)
  have hall (n : ℕ) (hn : n ≤ 9) :
      3*n ≤ ∑ i ∈ Finset.range (19*n), (if blue i then 1 else 0 : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Finset.sum_range_add]
      have h₁ := ih (by omega)
      have h₂ := hw n (by omega)
      omega
  simpa [blue] using hall 9 (by omega)

/-- The separation 30 for independent rows can be attained. -/
theorem tight_window_separation_sharp :
    ∃ L R : Finset ℕ, Free (· ∈ L) ∧ Free (· ∈ R) ∧
      (commonGaps (· ∈ L) (· ∈ R) 0).card = 3 ∧
      (commonGaps (· ∈ L) (· ∈ R) 30).card = 3 := by
  refine ⟨{2,3,5,6,12,13,15,16,32,33,35,36,42,43,45,46},
    {0,1,7,8,10,11,17,18,30,31,37,38,40,41,47,48},
    free_of_finset _ ?_,free_of_finset _ ?_,?_,?_⟩ <;> decide +kernel

/-- The exact forbidden-progression conclusion used in the project's R1
reduction holds whenever a reflected unit-step window starting at distance
1 through 48 from the board midpoint has at most three double-blue pairs. -/
theorem board349_tight_window (r : Fin 349 → Bool) {offset : ℕ}
    (hpos : 0 < offset) (hmax : offset ≤ 48)
    (htight : ((Finset.range 19).filter (fun i =>
      r (Fin.ofNat 349 (174-(offset+i))) = false ∧
      r (Fin.ofNat 349 (174+(offset+i))) = false)).card ≤ 3) :
    ∃ (b : Bool) (a d : Fin 349), 0 < d.val ∧
      a.val + (if b then 2 else 18)*d.val < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) →
        r (Fin.ofNat 349 (a.val+t.val*d.val)) = b := by
  let red := fun n : ℕ => n < 349 ∧ r (Fin.ofNat 349 n) = true
  by_contra hn
  have hred : Free red := by
    intro x y z hx hy hz hxy he
    let d := y-x
    have hd : 0 < d := by dsimp [d]; omega
    have hend : x+2*d = z := by dsimp [d]; omega
    have hz' := hz.1
    apply hn
    refine ⟨true,⟨x,hx.1⟩,⟨d,by omega⟩,hd,by simpa [hend] using hz',?_⟩
    intro t ht
    change r (Fin.ofNat 349 (x+t.val*d)) = true
    have ht' : t.val ≤ 2 := ht
    have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hcases with h | h | h
    · simpa [h] using hx.2
    · simpa [h,d, Nat.add_sub_of_le hxy.le] using hy.2
    · simpa [h,hend] using hz.2
  have hg : ((Finset.range 19).filter (fun i =>
      ¬ red (174-(offset+1*i)) ∧ ¬ red (174+(offset+1*i)))).card ≤ 3 := by
    apply le_trans (Finset.card_le_card ?_) htight
    intro i hi
    obtain ⟨hm,hl,hr⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hm
    exact Finset.mem_filter.mpr ⟨hm,by simpa [red,show 174-(offset+i)<349 by omega] using hl,
      by simpa [red,show 174+(offset+i)<349 by omega] using hr⟩
  obtain ⟨b,hb,hblue⟩ := tight_forces_blue_nineteen (N := 349) hred hpos
    (by decide : 0 < (1:ℕ)) (by omega) (by omega) hg
  apply hn
  refine ⟨false,⟨b,by omega⟩,1,by decide,by simpa using hb,?_⟩
  intro t _
  have hi : b+t.val < 349 := by have := t.isLt; omega
  simpa [red,hi] using hblue t.val t.isLt

#print axioms board349_tight_window
#print axioms tight_window_separation_sharp
#print axioms midpoint_twenty_seven
#print axioms tight_forces_blue_nineteen
#print axioms tight_window_separation
#print axioms classify_three
#print axioms realize_tight
#print axioms reflected_blue_pairs
#print axioms three_common_gaps_sharp
#print axioms three_common_gaps
end Green19PairedWindows
