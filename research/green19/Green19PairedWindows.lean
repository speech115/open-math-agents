import Mathlib

namespace Green19PairedWindows

/-- No nonconstant three-term progression lies in these marked positions. -/
def Free (R : ℕ → Prop) : Prop :=
  ∀ a b c, R a → R b → R c → a < b → a+c = 2*b → False

private def fits (i : ℕ) (used : List ℕ) : Bool :=
  used.all fun a => used.all fun b => decide (a+i ≠ 2*b)

/-- Decide whether a prefix with two progression-free colours can be extended
through the remaining positions while skipping at most `gaps` positions. -/
private def canExtend : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, i, gaps, l, r =>
    (fits i l && canExtend n (i+1) gaps (i::l) r) ||
    (fits i r && canExtend n (i+1) gaps l (i::r)) ||
    (0 < gaps && canExtend n (i+1) (gaps-1) l r)

private theorem fits_of_free {R : ℕ → Prop} (hR : Free R) {i : ℕ} (hi : R i)
    {l : List ℕ} (hl : ∀ x ∈ l, R x ∧ x < i) : fits i l = true := by
  simp only [fits,List.all_eq_true,decide_eq_true_eq]
  intro a ha b hb he
  exact hR a b i (hl a ha).1 (hl b hb).1 hi (by have := (hl a ha).2; omega) he

private theorem canExtend_of_cover {L R : ℕ → Prop} (hL : Free L) (hR : Free R)
    (n i gaps : ℕ) (l r : List ℕ) (holes : Finset ℕ)
    (hl : ∀ x ∈ l, L x ∧ x < i) (hr : ∀ x ∈ r, R x ∧ x < i)
    (hh : holes.card ≤ gaps)
    (hc : ∀ j, i ≤ j → j < i+n → j ∉ holes → L j ∨ R j) :
    canExtend n i gaps l r = true := by
  induction n generalizing i gaps l r holes with
  | zero => rfl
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
private theorem nineteen_fails : canExtend 19 0 2 [] [] = false := by decide +kernel

/-- In any two independently 3-AP-free rows of length 19, at least three
indices are unmarked in both rows. -/
theorem three_common_gaps {L R : ℕ → Prop} [DecidablePred L] [DecidablePred R]
    (hL : Free L) (hR : Free R) :
    3 ≤ ((Finset.range 19).filter (fun i => ¬ L i ∧ ¬ R i)).card := by
  by_contra! h
  let holes := (Finset.range 19).filter (fun i => ¬ L i ∧ ¬ R i)
  have ht := canExtend_of_cover hL hR 19 0 2 [] [] holes (by simp) (by simp)
    (show holes.card ≤ 2 by dsimp [holes]; omega) (by
      intro j _ hj hn
      by_contra! hnone
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnone⟩))
  simp [nineteen_fails] at ht

/-- The three common gaps are sharp even for disjoint rows. -/
theorem three_common_gaps_sharp :
    ∃ L R : Finset ℕ, Disjoint L R ∧ Free (· ∈ L) ∧ Free (· ∈ R) ∧
      ((Finset.range 19).filter (fun i => i ∉ L ∧ i ∉ R)).card = 3 := by
  let L : Finset ℕ := {0,3,4,7,9,12,13,16}
  let R : Finset ℕ := {1,2,5,6,14,15,17,18}
  have lift (S : Finset ℕ)
      (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → a+c ≠ 2*b) : Free (· ∈ S) :=
    fun a b c ha hb hc hab => h a ha b hb c hc hab
  exact ⟨L,R,by decide +kernel,lift L (by decide +kernel),lift R (by decide +kernel),
    by decide +kernel⟩

/-- On two reflected progressions of 19 sites, a coloring with no red
three-term progression has at least three pairs with two blue endpoints. -/
theorem reflected_blue_pairs {red : ℕ → Prop} [DecidablePred red] (hred : Free red)
    (center offset d : ℕ) (hd : 0 < d) (hfloor : offset+18*d ≤ center) :
    3 ≤ ((Finset.range 19).filter (fun i =>
      ¬ red (center-(offset+d*i)) ∧ ¬ red (center+(offset+d*i)))).card := by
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
  have hsets : (Finset.range 19).filter (fun i => ¬ L i ∧ ¬ R i) =
      (Finset.range 19).filter (fun i =>
        ¬ red (center-(offset+d*i)) ∧ ¬ red (center+(offset+d*i))) := by
    apply Finset.filter_congr
    intro i hi
    simp [L,R,Finset.mem_range.mp hi]
  rw [← hsets]
  exact three_common_gaps hL hR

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

#print axioms midpoint_twenty_seven
#print axioms reflected_blue_pairs
#print axioms three_common_gaps_sharp
#print axioms three_common_gaps
end Green19PairedWindows
