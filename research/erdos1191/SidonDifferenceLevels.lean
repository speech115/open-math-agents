import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
Finite criteria for the cross-block positive differences in Erdős problem 1191(ii).
A positive difference has level e when it is 2^e times an odd integer.
-/

namespace SidonDifferenceLevels

def AtLevel (d e : ℕ) : Prop := ∃ k : ℕ, d = 2 ^ e * (2 * k + 1)

def bitColor (L : Finset ℕ) (x : ℕ) : L → Fin 2 :=
  fun e ↦ ⟨(x / 2 ^ (e : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩

/-- At the exact level of a positive difference, its endpoints have opposite bits. -/
theorem opposite_bits {a b e : ℕ} (hba : b ≤ a) (h : AtLevel (a-b) e) :
    (a / 2^e) % 2 ≠ (b / 2^e) % 2 := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + 2^e * (2*k+1) := by omega
  rw [ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e)]
  omega

theorem colors_differ {L : Finset ℕ} {a b e : ℕ} (hba : b ≤ a)
    (h : AtLevel (a-b) e) (he : e ∈ L) : bitColor L a ≠ bitColor L b := by
  intro hcol
  exact opposite_bits hba h (congrArg Fin.val (congrFun hcol ⟨e,he⟩))

/-- Keeping a largest bit-color class removes all the specified levels at once. -/
theorem thin_levels (S L : Finset ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card * 2^L.card ∧
      ∀ a ∈ T, ∀ b ∈ T, b < a → ∀ e ∈ L, ¬ AtLevel (a-b) e := by
  classical
  let fiber := fun c : L → Fin 2 ↦ S.filter (fun x ↦ bitColor L x = c)
  obtain ⟨c, _, hc⟩ := Finset.univ.exists_max_image (fun c ↦ (fiber c).card) Finset.univ_nonempty
  refine ⟨fiber c, Finset.filter_subset _ _, ?_, ?_⟩
  · have h := Finset.card_le_mul_card_image_of_maps_to
        (s := S) (t := Finset.univ) (f := bitColor L) (fun _ _ ↦ Finset.mem_univ _)
        (fiber c).card hc
    simpa using h
  · intro a ha b hb hba e he h
    exact colors_differ hba.le h he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- If every pair is distinguished by a level in L, the bit signature is injective. -/
theorem card_le_of_supported (S L : Finset ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, b < a → ∃ e ∈ L, AtLevel (a-b) e) :
    S.card ≤ 2^L.card := by
  classical
  have hinj : Set.InjOn (bitColor L) (S : Set ℕ) := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with hab | hab | hba
    · obtain ⟨e, he, hv⟩ := h b hb a ha hab
      exact (colors_differ hab.le hv he heq.symm).elim
    · exact hab
    · obtain ⟨e, he, hv⟩ := h a ha b hb hba
      exact (colors_differ hba.le hv he heq).elim
  simpa using Finset.card_le_card_of_injOn (s := S) (t := Finset.univ)
    (bitColor L) (fun _ _ ↦ Finset.mem_univ _) hinj

theorem exists_level_below {d j : ℕ} (hd : 0 < d) (hj : d < 2^j) :
    ∃ e < j, AtLevel d e := by
  obtain ⟨e, m, ⟨k, hk⟩, hm⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  refine ⟨e, ?_, k, by simpa [hk, two_mul] using hm⟩
  have hle : 2^e ≤ d := by
    rw [hm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hj)

/-- Width alone bounds the number of marks surviving a forbidden set of levels. -/
theorem upper_bound_after_thinning (T L : Finset ℕ) {j : ℕ}
    (hw : ∀ a ∈ T, ∀ b ∈ T, b < a → a-b < 2^j)
    (h : ∀ a ∈ T, ∀ b ∈ T, b < a → ∀ e ∈ L, ¬ AtLevel (a-b) e) :
    T.card ≤ 2^((Finset.range j) \ L).card := by
  apply card_le_of_supported
  intro a ha b hb hba
  obtain ⟨e, hej, hv⟩ := exists_level_below (Nat.sub_pos_of_lt hba) (hw a ha b hb hba)
  exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hej, fun he ↦ h a ha b hb hba e he hv⟩, hv⟩

/-- Three blocks cannot pack more than 2^j triples if their entire level sets are disjoint. -/
theorem three_block_capacity (A B C X Y Z : Finset ℕ) {j : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, b < a → ∃ e ∈ X, AtLevel (a-b) e)
    (hB : ∀ a ∈ B, ∀ b ∈ B, b < a → ∃ e ∈ Y, AtLevel (a-b) e)
    (hC : ∀ a ∈ C, ∀ b ∈ C, b < a → ∃ e ∈ Z, AtLevel (a-b) e)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hw : X ∪ Y ∪ Z ⊆ Finset.range j) :
    A.card * B.card * C.card ≤ 2^j := by
  have hc := Finset.card_le_card hw
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
    Finset.card_union_of_disjoint hXY, Finset.card_range] at hc
  calc
    _ ≤ (2^X.card * 2^Y.card) * 2^Z.card := Nat.mul_le_mul
      (Nat.mul_le_mul (card_le_of_supported A X hA) (card_le_of_supported B Y hB))
      (card_le_of_supported C Z hC)
    _ = 2^(X.card+Y.card+Z.card) := by simp [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hc

/-- If only D may be used by several blocks, each such level contributes at most
two further occurrences beyond the first. This bound allows triple overlap. -/
theorem overlap_budget {X Y Z D : Finset ℕ} {j : ℕ}
    (hw : X ∪ Y ∪ Z ⊆ Finset.range j)
    (hXY : X ∩ Y ⊆ D) (hXZ : X ∩ Z ⊆ D) (hYZ : Y ∩ Z ⊆ D) :
    X.card + Y.card + Z.card ≤ j + 2*D.card := by
  have hUZ : (X ∪ Y) ∩ Z ⊆ D := by
    intro e he
    obtain ⟨hU, hZ⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp hU with hX | hY
    · exact hXZ (Finset.mem_inter.mpr ⟨hX, hZ⟩)
    · exact hYZ (Finset.mem_inter.mpr ⟨hY, hZ⟩)
  have hu := Finset.card_le_card hw
  rw [Finset.card_range] at hu
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  have h3 := Finset.card_le_card hXY
  have h4 := Finset.card_le_card hUZ
  omega

/-- For three blocks of size at least 2^k, at least (3k-j)/2 levels have to
be shared if all levels lie below j. This concerns levels, not equal lengths. -/
theorem many_shared_levels (A B C X Y Z D : Finset ℕ) {j k : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, b < a → ∃ e ∈ X, AtLevel (a-b) e)
    (hB : ∀ a ∈ B, ∀ b ∈ B, b < a → ∃ e ∈ Y, AtLevel (a-b) e)
    (hC : ∀ a ∈ C, ∀ b ∈ C, b < a → ∃ e ∈ Z, AtLevel (a-b) e)
    (hsizeA : 2^k ≤ A.card) (hsizeB : 2^k ≤ B.card) (hsizeC : 2^k ≤ C.card)
    (hw : X ∪ Y ∪ Z ⊆ Finset.range j)
    (hXY : X ∩ Y ⊆ D) (hXZ : X ∩ Z ⊆ D) (hYZ : Y ∩ Z ⊆ D) :
    3*k ≤ j + 2*D.card := by
  have h {T L : Finset ℕ} (hs : 2^k ≤ T.card)
      (hv : ∀ a ∈ T, ∀ b ∈ T, b < a → ∃ e ∈ L, AtLevel (a-b) e) : k ≤ L.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans (card_le_of_supported T L hv))
  have ha := h hsizeA hA
  have hb := h hsizeB hB
  have hc := h hsizeC hC
  have hd := overlap_budget hw hXY hXZ hYZ
  omega

/-- Two marks with the same signature are congruent modulo 2^t, provided L
contains every realized level below t. -/
theorem same_color_dvd {S L : Finset ℕ} {a b t : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hba : b < a) (hc : bitColor L a = bitColor L b)
    (hL : ∀ x ∈ S, ∀ y ∈ S, y < x → ∀ e < t, AtLevel (x-y) e → e ∈ L) :
    2^t ∣ a-b := by
  obtain ⟨e, m, ⟨k, hk⟩, hd⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.sub_pos_of_lt hba).ne'
  have hv : AtLevel (a-b) e := ⟨k, by simpa [hk, two_mul] using hd⟩
  by_cases he : e < t
  · exact (colors_differ hba.le hv (hL a ha b hb hba e he hv) hc).elim
  · exact (pow_dvd_pow 2 (by omega : t ≤ e)).trans ⟨m, hd⟩

/-- The pair count in the color classes uses Sidon uniqueness only once, across
all classes: each positive multiple of 2^t can occur in at most one pair. -/
theorem sidon_level_energy (S L : Finset ℕ) (t W : ℕ)
    (hS : IsSidon (S : Set ℕ))
    (hw : ∀ a ∈ S, ∀ b ∈ S, b < a → a-b < 2^t * W)
    (hL : ∀ a ∈ S, ∀ b ∈ S, b < a → ∀ e < t, AtLevel (a-b) e → e ∈ L) :
    S.card^2 ≤ 2^L.card * (S.card + 2*W) := by
  classical
  let colors : Finset (L → Fin 2) := Finset.univ
  let F := fun c : L → Fin 2 ↦ S.filter (fun a ↦ bitColor L a = c)
  let P := (S ×ˢ S).filter (fun p ↦ p.1 < p.2 ∧ bitColor L p.1 = bitColor L p.2)
  have hP (a b : ℕ) : (a,b) ∈ P ↔ a ∈ S ∧ b ∈ S ∧ a < b ∧ bitColor L a = bitColor L b := by
    simp [P, and_assoc]
  have hcount : P.card ≤ W := by
    rw [← Finset.card_range W]
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.2-p.1)/2^t)
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb,hab,_⟩ := (hP a b).mp hp
      apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (by simpa [mul_comm] using hw b hb a ha hab)
    · rintro ⟨a,b⟩ hp ⟨u,v⟩ hq heq
      obtain ⟨ha,hb,hab,h1⟩ := (hP a b).mp hp
      obtain ⟨hu,hv,huv,h2⟩ := (hP u v).mp hq
      have hdiv := congrArg (· * 2^t) heq
      change (b-a)/2^t*2^t = (v-u)/2^t*2^t at hdiv
      rw [Nat.div_mul_cancel (same_color_dvd hb ha hab h1.symm hL),
          Nat.div_mul_cancel (same_color_dvd hv hu huv h2.symm hL)] at hdiv
      rcases hS b hb v hv u hu a ha (by omega) with he | he
      · exact Prod.ext he.2.symm he.1
      · omega
  have hsum : S.card = ∑ c ∈ colors, (F c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hpairs : P.card = ∑ c ∈ colors, (F c).card.choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := colors) (f := fun p ↦ bitColor L p.1)
      (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.card_product_filter_lt]
    apply congrArg Finset.card
    ext ⟨a,b⟩
    simp [P, F]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hab,he⟩,hc⟩
      exact ⟨⟨⟨ha,hc⟩,hb,he.symm.trans hc⟩,hab⟩
    · rintro ⟨⟨⟨ha,hac⟩,hb,hbc⟩,hab⟩
      exact ⟨⟨⟨ha,hb⟩,hab,hac.trans hbc.symm⟩,hac⟩
  have hsquare (n : ℕ) : n^2 = n + 2*n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith
  calc
    S.card^2 = (∑ c ∈ colors, (F c).card)^2 := by rw [← hsum]
    _ ≤ colors.card * ∑ c ∈ colors, (F c).card^2 := sq_sum_le_card_mul_sum_sq
    _ = 2^L.card * (S.card + 2*P.card) := by
      simp_rw [hsquare]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum, ← hpairs]
      simp [colors]
    _ ≤ _ := by gcongr

/-- Near the square-root density, polynomial losses allow at most logarithmically
many missing levels in the lower half of the binary positions. -/
theorem missing_low_levels (S L : Finset ℕ) {t j K : ℕ} (ht : 2*t ≤ j)
    (hS : IsSidon (S : Set ℕ))
    (hw : ∀ a ∈ S, ∀ b ∈ S, b < a → a-b < 2^j)
    (hsize : 2^j ≤ S.card^2 * K) (hsub : L ⊆ Finset.range t)
    (hL : ∀ a ∈ S, ∀ b ∈ S, b < a → ∀ e < t, AtLevel (a-b) e → e ∈ L) :
    2^((Finset.range t) \ L).card ≤ 4*K := by
  have hsplit : 2^t * 2^(j-t) = (2:ℕ)^j := by rw [← pow_add]; congr 1; omega
  have hbase := sidon_level_energy S ∅ 0 (2^j) hS (by simpa using hw) (by simp)
  simp only [Finset.card_empty, pow_zero, one_mul] at hbase
  have hglobal : S.card^2 ≤ 4*2^j := by
    have hpos := Nat.two_pow_pos j
    by_cases hn : S.card ≤ 1
    · have hsq := Nat.pow_le_pow_left hn 2
      simp only [one_pow] at hsq
      omega
    · have htw : S.card*2 ≤ S.card^2 := by nlinarith [Nat.mul_le_mul_left S.card (show 2 ≤ S.card by omega)]
      omega
  have hpower : (2^t)^2 ≤ (2:ℕ)^j := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbound : S.card * 2^t ≤ 2 * 2^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, mul_pow]
    calc
      _ ≤ (4 * 2^j) * 2^j := Nat.mul_le_mul hglobal hpower
      _ = _ := by ring
  have henergy := sidon_level_energy S L t (2^(j-t)) hS (by rwa [hsplit]) hL
  let m := ((Finset.range t) \ L).card
  have hcount : m + L.card = t := by simpa [m] using Finset.card_sdiff_add_card_eq_card hsub
  have hscaled : 2^m * S.card^2 ≤ 4 * 2^j := calc
    _ ≤ 2^m * (2^L.card * (S.card + 2*2^(j-t))) := Nat.mul_le_mul_left _ henergy
    _ = S.card * 2^t + 2*(2^t * 2^(j-t)) := by rw [← mul_assoc, ← pow_add, hcount]; ring
    _ ≤ 4 * 2^j := by rw [hsplit]; omega
  apply Nat.le_of_mul_le_mul_right (c := 2^j) _ (Nat.two_pow_pos j)
  calc
    2^m * 2^j ≤ 2^m * (S.card^2 * K) := Nat.mul_le_mul_left _ hsize
    _ ≤ (4 * 2^j) * K := by rw [← mul_assoc]; exact Nat.mul_le_mul_right K hscaled
    _ = 4*K*2^j := by ring

/-- The low levels realized in both Sidon blocks fill the range, with at most
logarithmically many exceptions for polynomial density losses K and M. -/
theorem common_low_levels (A B X Y : Finset ℕ) {i j t K M : ℕ}
    (hti : 2*t ≤ i) (htj : 2*t ≤ j) (hA : IsSidon (A : Set ℕ)) (hB : IsSidon (B : Set ℕ))
    (hwA : ∀ a ∈ A, ∀ b ∈ A, b < a → a-b < 2^i)
    (hwB : ∀ a ∈ B, ∀ b ∈ B, b < a → a-b < 2^j)
    (hsizeA : 2^i ≤ A.card^2*K) (hsizeB : 2^j ≤ B.card^2*M)
    (hX : X ⊆ Finset.range t) (hY : Y ⊆ Finset.range t)
    (hx : ∀ a ∈ A, ∀ b ∈ A, b < a → ∀ e < t, AtLevel (a-b) e → e ∈ X)
    (hy : ∀ a ∈ B, ∀ b ∈ B, b < a → ∀ e < t, AtLevel (a-b) e → e ∈ Y) :
    2^((Finset.range t) \ (X ∩ Y)).card ≤ 16*K*M := by
  have ha := missing_low_levels A X hti hA hwA hsizeA hX hx
  have hb := missing_low_levels B Y htj hB hwB hsizeB hY hy
  rw [Finset.sdiff_inter_distrib_right]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_union_le _ _)).trans
    (by rw [pow_add]; exact (Nat.mul_le_mul ha hb).trans_eq (by ring))

/-- Squaring absorbs one more bit of an integer congruence modulo a power of two. -/
theorem square_lift {x y : ℤ} {j : ℕ} (h : x ≡ y [ZMOD (2:ℤ)^(j+2)]) :
    x^2 ≡ y^2 [ZMOD (2:ℤ)^(j+3)] := by
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp h
  have hd : (2:ℤ) ∣ y-x := by
    simpa using (show (2:ℤ)^1 ∣ (2:ℤ)^(j+2) from pow_dvd_pow _ (by omega)).trans
      (Int.modEq_iff_dvd.mp h)
  have hs : (2:ℤ) ∣ y+x := by omega
  obtain ⟨v, hv⟩ := hs
  apply Int.modEq_iff_dvd.mpr
  use w*v
  calc
    y^2 - x^2 = (y-x)*(y+x) := by ring
    _ = 2^(j+3)*(w*v) := by rw [hw, hv, pow_succ (2:ℤ) (j+2)]; ring

/-- The exponent map for base 25 shifts every finite two-adic precision by three. -/
theorem pow25_difference (b n t : ℕ) :
    ((25:ℤ)^b ≡ (25:ℤ)^(b+n) [ZMOD (2:ℤ)^(t+3)]) ↔ 2^t ∣ n := by
  have h24 : emultiplicity (2:ℤ) (25-1) = (3:ℕ) :=
    emultiplicity_eq_coe.mpr (by decide)
  have hLTE := Int.two_pow_sub_pow' (x := 25) (y := 1) n (by decide) (by decide)
  rw [one_pow, h24] at hLTE
  have hodd : ¬ (2:ℤ) ∣ 25^b :=
    fun hd ↦ (Int.not_even_iff_odd.mpr ((by decide : Odd (25:ℤ)).pow)).elim (even_iff_two_dvd.mpr hd)
  have hfactor : (25:ℤ)^(b+n)-25^b = 25^b*(25^n-1) := by rw [pow_add]; ring
  rw [Int.modEq_iff_dvd, hfactor, pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul Int.prime_two, emultiplicity_eq_zero.mpr hodd, zero_add, hLTE]
  have hcast : (2:ℕ)^t ∣ n ↔ (2:ℤ)^t ∣ (n:ℤ) := by norm_cast
  rw [hcast, pow_dvd_iff_le_emultiplicity, Nat.cast_add, add_comm (t:ℕ∞)]
  exact ENat.add_le_add_iff_left (ENat.natCast_ne_top 3)

/-- A signed discrete-log representative loses its sign on squaring. -/
theorem signed_square {p : ℤ} {a j : ℕ}
    (hp : p ≡ 5^a [ZMOD (2:ℤ)^(j+2)] ∨ -p ≡ 5^a [ZMOD (2:ℤ)^(j+2)]) :
    p^2 ≡ 25^a [ZMOD (2:ℤ)^(j+3)] := by
  have hs : ((5:ℤ)^a)^2 = 25^a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rcases hp with hp | hp
  · simpa only [hs] using square_lift hp
  · simpa only [hs, neg_sq] using square_lift hp

/-- Read every common low exponent bit from the original signed residues, without logs. -/
theorem signed_log_precision {p q : ℤ} {a b j t : ℕ} (hba : b ≤ a) (ht : t ≤ j)
    (hp : p ≡ 5^a [ZMOD (2:ℤ)^(j+2)] ∨ -p ≡ 5^a [ZMOD (2:ℤ)^(j+2)])
    (hq : q ≡ 5^b [ZMOD (2:ℤ)^(j+2)] ∨ -q ≡ 5^b [ZMOD (2:ℤ)^(j+2)]) :
    2^t ∣ a-b ↔ (2:ℤ)^(t+3) ∣ p^2-q^2 := by
  have hd : (2:ℤ)^(t+3) ∣ (2:ℤ)^(j+3) := pow_dvd_pow _ (by omega)
  have hP := (signed_square hp).of_dvd hd
  have hQ := (signed_square hq).of_dvd hd
  have hb := pow25_difference b (a-b) t
  rw [show b+(a-b)=a by omega] at hb
  rw [← hb, ← Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hQ.trans (h.trans hP.symm), fun h ↦ hQ.symm.trans (h.trans hP)⟩

theorem atLevel_iff {d e : ℕ} :
    AtLevel d e ↔ 2^e ∣ d ∧ ¬2^(e+1) ∣ d := by
  have hp := Nat.two_pow_pos e
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left hp.ne']
    omega
  · rintro ⟨⟨w, rfl⟩, hn⟩
    rw [pow_succ, mul_dvd_mul_iff_left hp.ne'] at hn
    exact ⟨w/2, by rw [show 2*(w/2)+1=w by omega]⟩

/-- All exact levels below t of the positive differences in S. -/
def spectrum (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun e ↦ ∃ a ∈ S, ∃ b ∈ S, b < a ∧
    2^e ∣ a-b ∧ ¬2^(e+1) ∣ a-b)

theorem spectrum_mem {S : Finset ℕ} {t e : ℕ} :
    e ∈ spectrum S t ↔ e < t ∧ ∃ a ∈ S, ∃ b ∈ S, b < a ∧ AtLevel (a-b) e := by
  simp [spectrum, atLevel_iff]

/-- Concrete two-block bound using only widths, sizes, and the Sidon property. -/
theorem common_difference_spectrum (A B : Finset ℕ) {i j t K M : ℕ}
    (hti : 2*t ≤ i) (htj : 2*t ≤ j) (hA : IsSidon (A : Set ℕ)) (hB : IsSidon (B : Set ℕ))
    (hwA : ∀ a ∈ A, ∀ b ∈ A, b < a → a-b < 2^i)
    (hwB : ∀ a ∈ B, ∀ b ∈ B, b < a → a-b < 2^j)
    (hsizeA : 2^i ≤ A.card^2*K) (hsizeB : 2^j ≤ B.card^2*M) :
    2^((Finset.range t) \ (spectrum A t ∩ spectrum B t)).card ≤ 16*K*M := by
  apply common_low_levels A B _ _ hti htj hA hB hwA hwB hsizeA hsizeB
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  all_goals
    intro a ha b hb hab e he hval
    exact spectrum_mem.mpr ⟨he, a, ha, b, hb, hab, hval⟩

/-- In a j-bit block the exact level e<j of a positive exponent difference is precisely
the exact level e+3 of the difference between the corresponding prime squares. -/
theorem signed_log_level {p q : ℤ} {a b j e : ℕ} (hba : b ≤ a) (he : e < j)
    (hp : p ≡ 5^a [ZMOD (2:ℤ)^(j+2)] ∨ -p ≡ 5^a [ZMOD (2:ℤ)^(j+2)])
    (hq : q ≡ 5^b [ZMOD (2:ℤ)^(j+2)] ∨ -q ≡ 5^b [ZMOD (2:ℤ)^(j+2)]) :
    AtLevel (a-b) e ↔ (2:ℤ)^(e+3) ∣ p^2-q^2 ∧ ¬(2:ℤ)^(e+4) ∣ p^2-q^2 := by
  rw [atLevel_iff, signed_log_precision hba he.le hp hq,
    signed_log_precision hba (Nat.succ_le_of_lt he) hp hq]

/-- The earlier recorded collision between blocks 61 and 92 lies at level 3.
The two within-block prime-square differences both have level 6. -/
theorem recorded_collision_levels :
    AtLevel (1535150518746711318-24443979214761998) 3 ∧
    1535150518746711318-24443979214761998 =
      2870164041054357648742673435-2870164039543651109210724115 ∧
    (64:ℤ) ∣ (23232023:ℤ)^2-22169911^2 ∧ ¬(128:ℤ) ∣ (23232023:ℤ)^2-22169911^2 ∧
    (64:ℤ) ∣ (587747760029:ℤ)^2-632187771587^2 ∧
      ¬(128:ℤ) ∣ (587747760029:ℤ)^2-632187771587^2 := by
  rw [atLevel_iff]
  decide

#print axioms common_difference_spectrum
#print axioms common_low_levels
#print axioms missing_low_levels
#print axioms sidon_level_energy
#print axioms many_shared_levels
#print axioms recorded_collision_levels
#print axioms signed_log_level
#print axioms thin_levels
#print axioms upper_bound_after_thinning
#print axioms three_block_capacity

end SidonDifferenceLevels
