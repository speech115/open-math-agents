import FormalConjectures.ErdosProblems.«359»
import Mathlib

/-!
# The MacMahon sequence on dyadic intervals (Erdős problem 359, part ii)

For a cutoff `X`, `holes A X` collects the integers in `(X, 2*X]` that are missing
from sums of two or more consecutive terms of the known prefix. `prefix_step`
recovers exactly which holes become new terms. `counts` bounds the overcount by
`sqrt (2*X)`. Adding these estimates gives `cumulative` and the equivalent
formulation of the conjectured power bound in `growth_iff_holes`.

`holes_as_translates` describes the missing sums using prefix sums. The example
`linear_dyadic_holes` shows where a lower bound must use the greedy hypothesis.
-/
namespace MacMahonDoubling
open Finset Erdos359
open scoped Classical
noncomputable section

def block (A : ℕ → ℕ) (a b : ℕ) : ℕ := ∑ i ∈ Icc a b, A i

private lemma index_bound {A : ℕ → ℕ} (h : IsGoodFor A 1) (i : ℕ) : i+1 ≤ A i := by
  induction i with
  | zero => simp [h.1]
  | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h.2.1 (Nat.lt_succ_self i)))

private lemma two_terms {A : ℕ → ℕ} {a b i j : ℕ}
    (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) : A i+A j ≤ block A a b := by
  have sub : ({i,j} : Finset ℕ) ⊆ Icc a b := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_Icc.mpr ⟨hai,by omega⟩
    · obtain rfl := mem_singleton.mp hk
      exact mem_Icc.mpr ⟨by omega,hjb⟩
  simpa [block,hij.ne] using (sum_le_sum_of_subset_of_nonneg (f := A) sub (fun _ _ _ => Nat.zero_le _))

private lemma cover {A : ℕ → ℕ} (h : IsGoodFor A 1) (j x : ℕ) (hx : 0 < x)
    (hj : x ≤ A j) : ∃ a b, a ≤ b ∧ b ≤ j ∧ block A a b = x := by
  induction j with
  | zero =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    simp [block,h.1]
    rw [h.1] at hj
    omega
  | succ j ih =>
    by_cases old : x ≤ A j
    · obtain ⟨a,b,hab,hb,he⟩ := ih old
      exact ⟨a,b,hab,by omega,he⟩
    by_cases eq : x=A (j+1)
    · exact ⟨j+1,j+1,le_rfl,le_rfl,by simp [block,eq]⟩
    by_contra! hn
    apply eq
    apply le_antisymm hj
    apply (h.2.2 j).2
    refine ⟨by omega,?_⟩
    intro a b sub he
    by_cases ab : a ≤ b
    · have bh := sub (mem_Icc.mpr ⟨ab,le_rfl⟩)
      exact hn a b ab (Nat.le_succ_of_le (mem_Iic.mp bh)) he.symm
    · simp [Icc_eq_empty_of_lt (by omega : b<a)] at he
      omega

/-- Every positive integer outside the sequence is represented by a block of length
at least two. Each chosen term has only its singleton representation. -/
theorem term_iff {A : ℕ → ℕ} (h : IsGoodFor A 1) {x : ℕ} (hx : 0 < x) :
    (∃ k, A k = x) ↔ ¬ ∃ a b, a < b ∧ block A a b = x := by
  constructor
  · rintro ⟨k,rfl⟩ ⟨a,b,hab,he⟩
    have low := two_terms (A := A) (a := a) (b := b) le_rfl hab le_rfl
    have := index_bound h a
    have hbk : b < k := h.2.1.lt_iff_lt.mp (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    apply (h.2.2 j).1.2 a b _ he.symm
    intro i hi
    exact mem_Iic.mpr ((mem_Icc.mp hi).2.trans (by omega))
  · intro no
    obtain ⟨a,b,hab,_,he⟩ := cover h x x hx (by have := index_bound h x; omega)
    have eq : a=b := by by_contra hn; exact no ⟨a,b,by omega,he⟩
    exact ⟨b,by simpa [eq,block] using he⟩

def cutoff (A : ℕ → ℕ) (X : ℕ) := ((range (X+1)).filter (fun i => A i ≤ X)).card

private lemma cutoff_property {A : ℕ → ℕ} (h : IsGoodFor A 1) (X i : ℕ) :
    i < cutoff A X ↔ A i ≤ X := by
  have exists_gt : ∃ j, X < A j := ⟨X,by have := index_bound h X; omega⟩
  let b := Nat.find exists_gt
  have hb : X < A b := Nat.find_spec exists_gt
  have hf (j : ℕ) : j < b ↔ A j ≤ X := by
    constructor
    · intro hj; exact le_of_not_gt (Nat.find_min exists_gt hj)
    · intro hj; by_contra! hn; have := h.2.1.monotone hn; omega
  have bins : (range (X+1)).filter (fun j => A j ≤ X) = range b := by
    ext j
    simp only [mem_filter,mem_range,hf]
    have := index_bound h j
    omega
  simp only [cutoff,bins,card_range,hf]

def holes (A : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter fun v => ¬ ∃ a b, a<b ∧ A b ≤ X ∧ block A a b=v

def newTerms (A : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter fun v => ∃ k, A k=v

def boundary (A : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (range (cutoff A X)).image (fun a => block A a (cutoff A X))

theorem doubling {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    newTerms A X = holes A X \ boundary A X := by
  let B := cutoff A X
  have big : X < A B := lt_of_not_ge (fun hh => (lt_irrefl B) ((cutoff_property h X B).mpr hh))
  ext v
  simp only [newTerms,holes,boundary,mem_sdiff,mem_filter,mem_image,mem_range,mem_Ioc]
  change (X<v ∧ v≤2*X) ∧ (∃ i,A i=v) ↔
    ((X<v ∧ v≤2*X) ∧ ¬ ∃ a b,a<b ∧ A b≤X ∧ block A a b=v) ∧
    ¬ ∃ a, a<B ∧ block A a B=v
  constructor
  · rintro ⟨hv,term⟩
    have no := (term_iff h (by omega : 0<v)).mp term
    exact ⟨⟨hv,fun ⟨a,b,hab,_,he⟩ => no ⟨a,b,hab,he⟩⟩,
      fun ⟨a,ha,he⟩ => no ⟨a,B,ha,he⟩⟩
  · rintro ⟨⟨hv,old⟩,cross⟩
    refine ⟨hv,(term_iff h (by omega)).mpr ?_⟩
    rintro ⟨a,b,hab,he⟩
    rcases lt_trichotomy b B with hb|rfl|hb
    · exact old ⟨a,b,hab,(cutoff_property h X b).mp hb,he⟩
    · exact cross ⟨a,hab,he⟩
    · have ab : a ≤ b-1 := by omega
      have low := two_terms (A := A) (a := a) (b := b) ab (by omega : b-1<b) le_rfl
      have h₁ := h.2.1.monotone (by omega : B≤b-1)
      have h₂ := h.2.1.monotone hb.le
      omega

private lemma last_term {A : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
    block A a b = (∑ j ∈ Ico a b, A j) + A b := by
  rw [block,←Ico_add_one_right_eq_Icc,sum_Ico_succ_top hab]

private lemma triangle {A : ℕ → ℕ} (h : IsGoodFor A 1) (a l : ℕ) :
    l*(l+1) ≤ 2 * ∑ j ∈ Ico a (a+l), A j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [←Nat.add_assoc, sum_Ico_succ_top (by omega)]
    have hi := index_bound h (a+l)
    nlinarith

private lemma hole_above_cutoff {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) {v : ℕ}
    (hv : v ∈ holes A X) : A (cutoff A X) ≤ v := by
  by_cases cross : v ∈ boundary A X
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp cross
    rw [last_term (mem_range.mp ha).le]; omega
  · have inSeq : v ∈ newTerms A X := (doubling h X).symm ▸ mem_sdiff.mpr ⟨hv,cross⟩
    obtain ⟨i,hi⟩ := (mem_filter.mp inSeq).2
    have above := (mem_Ioc.mp (mem_filter.mp hv).1).1
    have ge : cutoff A X ≤ i := by
      by_contra! hh
      have := (cutoff_property h X i).mp hh
      omega
    exact hi ▸ h.2.1.monotone ge

theorem first_hole {A : ℕ → ℕ} (h : IsGoodFor A 1) {X : ℕ} (hs : (holes A X).Nonempty) :
    (holes A X).min' hs = A (cutoff A X) := by
  let B := cutoff A X
  have big : X < A B := lt_of_not_ge fun hh => (lt_irrefl B) ((cutoff_property h X B).mpr hh)
  have atmost : A B ≤ 2*X := by
    obtain ⟨v,hv⟩ := hs
    exact (hole_above_cutoff h X hv).trans (mem_Ioc.mp (mem_filter.mp hv).1).2
  have term : A B ∈ newTerms A X := mem_filter.mpr ⟨mem_Ioc.mpr ⟨big,atmost⟩,B,rfl⟩
  rw [doubling h X] at term
  exact le_antisymm (min'_le _ _ (mem_sdiff.mp term).1)
    (hole_above_cutoff h X (min'_mem _ hs))

/-- Compute the next dyadic slab from the old prefix alone. -/
theorem prefix_step {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    newTerms A X =
      if hs : (holes A X).Nonempty then
        holes A X \ (range (cutoff A X)).image (fun a =>
          (∑ i ∈ Ico a (cutoff A X), A i) + (holes A X).min' hs)
      else ∅ := by
  rw [doubling h X]
  split_ifs with hs
  · rw [first_hole h hs]
    congr 1
    exact image_congr (fun i hi => last_term (mem_range.mp hi).le)
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- At most sqrt(2X) apparent holes disappear when the first new term is taken. -/
theorem boundary_error {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    (holes A X ∩ boundary A X).card ≤ Nat.sqrt (2*X) := by
  let B := cutoff A X
  have big : X < A B := lt_of_not_ge fun hh => (lt_irrefl B) ((cutoff_property h X B).mpr hh)
  let f (l : ℕ) := block A (B-l) B
  have sub : holes A X ∩ boundary A X ⊆ (Icc 1 (Nat.sqrt (2*X))).image f := by
    intro v hv
    obtain ⟨hh,hb⟩ := mem_inter.mp hv
    have upper := (mem_Ioc.mp (mem_filter.mp hh).1).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have haB : a<B := mem_range.mp ha
    have tri := triangle h a (B-a)
    rw [Nat.add_sub_of_le haB.le] at tri
    change block A a B ≤ 2*X at upper
    rw [last_term haB.le] at upper
    refine mem_image.mpr ⟨B-a,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr ?_⟩,?_⟩
    · nlinarith [Nat.zero_le (B-a)]
    · dsimp [f,B]; congr 1; omega
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Nat.card_Icc]))

theorem counts {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    (newTerms A X).card ≤ (holes A X).card ∧
    (holes A X).card ≤ (newTerms A X).card + Nat.sqrt (2*X) := by
  have id := card_sdiff_add_card_inter (holes A X) (boundary A X)
  rw [←doubling h X] at id
  have := boundary_error h X
  omega

private lemma cutoff_mono {A : ℕ → ℕ} (h : IsGoodFor A 1) {X Y : ℕ} (hxy : X ≤ Y) :
    cutoff A X ≤ cutoff A Y := by
  by_contra! hn
  have hx := (cutoff_property h X _).mp hn
  exact (lt_irrefl _) ((cutoff_property h Y _).mpr (hx.trans hxy))

theorem slab_count {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    cutoff A X + (newTerms A X).card = cutoff A (2*X) := by
  have repr : newTerms A X = (Ico (cutoff A X) (cutoff A (2*X))).image A := by
    ext v
    simp only [newTerms,mem_filter,mem_Ioc,mem_image,mem_Ico]
    constructor
    · rintro ⟨⟨lo,hi⟩,i,rfl⟩
      exact ⟨i,⟨le_of_not_gt (fun hh => lo.not_ge ((cutoff_property h X i).mp hh)),
        (cutoff_property h _ _).mpr hi⟩,rfl⟩
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      exact ⟨⟨lt_of_not_ge (fun hh => lo.not_gt ((cutoff_property h X i).mpr hh)),
        (cutoff_property h _ _).mp hi⟩,i,rfl⟩
  rw [repr,card_image_of_injective _ h.2.1.injective,Nat.card_Ico]
  exact Nat.add_sub_of_le (cutoff_mono h (by omega))

/-- Sum of preliminary hole counts in the dyadic shells up to 4^m, including the initial 1. -/
def budget (A : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ j ∈ range m, ((holes A (4^j)).card + (holes A (2*4^j)).card)

/-- The error over the entire prefix is at most 4(2^m-1). -/
theorem cumulative {A : ℕ → ℕ} (h : IsGoodFor A 1) (m : ℕ) :
    cutoff A (4^m) ≤ budget A m ∧
    budget A m + 4 ≤ cutoff A (4^m) + 4*2^m := by
  induction m with
  | zero =>
    have pos := (cutoff_property h 1 0).mpr h.1.le
    have one : cutoff A 1 ≤ 1 := by
      by_contra! hh
      have := (cutoff_property h 1 1).mp hh
      have := index_bound h 1
      omega
    simp only [budget,range_zero,sum_empty,add_zero,pow_zero]
    omega
  | succ m ih =>
    let X := 4^m
    have four : 4^(m+1) = 2*(2*X) := by dsimp [X]; rw [pow_succ]; ring
    have next : budget A (m+1) = budget A m + (holes A X).card + (holes A (2*X)).card := by
      simp [budget,sum_range_succ,X,add_assoc]
    have eq1 := slab_count h X
    have eq2 := slab_count h (2*X)
    obtain ⟨l₁,u₁⟩ := counts h X
    obtain ⟨l₂,u₂⟩ := counts h (2*X)
    have sq : (2^m)*(2^m) = X := by
      change 2^m * 2^m = 4^m
      rw [←mul_pow]; rfl
    have bound (z : ℕ) (hz : z ≤ 4*X) : z.sqrt ≤ 2*2^m := by
      have he := Nat.sqrt_le' z
      by_contra! hn
      nlinarith
    have b₁ := bound (2*X) (by omega)
    have b₂ := bound (2*(2*X)) (by omega)
    change cutoff A X ≤ budget A m ∧ budget A m+4 ≤ cutoff A X+4*2^m at ih
    rw [four,next,pow_succ]
    omega

/-- The desk bound is equivalent to finding enough holes in old-prefix sumsets.
All counts on the right use only preceding dyadic prefixes. -/
theorem growth_iff_holes {A : ℕ → ℕ} (h : IsGoodFor A 1) :
    (∀ r : ℕ, 1 ≤ r → ∃ K, ∀ k : ℕ, K ≤ k → (A k)^r ≤ k^(r+1)) ↔
    (∀ r : ℕ, 1 ≤ r → ∃ K, ∀ k : ℕ, K ≤ k →
      ∃ m : ℕ, (4^m)^r ≤ k^(r+1) ∧ 5*k+1 ≤ budget A m) := by
  constructor
  · intro hp r hr
    obtain ⟨K,hK⟩ := hp (2*r) (by omega)
    let C := 4^(2*r)*5^(2*r+1)
    refine ⟨max K C,fun k hk => ?_⟩
    have hkl : C ≤ k := (le_max_right _ _).trans hk
    have hlarge : K ≤ 5*k := by have := (le_max_left K C).trans hk; omega
    let v := A (5*k)
    let m := Nat.log 4 v + 1
    have hv : 0 < v := by have := index_bound h (5*k); dsimp [v]; omega
    have upper : 4^m ≤ 4*v := by
      have := Nat.pow_log_le_self 4 hv.ne'
      dsimp [m]
      rw [pow_succ]; omega
    have past : 5*k < cutoff A (4^m) :=
      (cutoff_property h _ _).mpr (Nat.lt_pow_succ_log_self (by decide : 1<4) v).le
    refine ⟨m,?_,(Nat.succ_le_of_lt past).trans (cumulative h m).1⟩
    have pw : (4^m)^(2*r) ≤ k^((r+1)*2) := calc
      _ ≤ (4*v)^(2*r) := Nat.pow_le_pow_left upper _
      _ = 4^(2*r)*v^(2*r) := mul_pow ..
      _ ≤ 4^(2*r)*(5*k)^(2*r+1) := Nat.mul_le_mul_left _ (hK _ hlarge)
      _ = C*k^(2*r+1) := by rw [mul_pow]; dsimp [C]; ring
      _ ≤ k*k^(2*r+1) := Nat.mul_le_mul_right _ hkl
      _ = k^((r+1)*2) := by rw [show (r+1)*2 = (2*r+1)+1 by omega,pow_succ]; ring
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      ((4^m)^r)^2 = (4^m)^(2*r) := by
        rw [← pow_mul (4^m) r 2, Nat.mul_comm r 2]
      _ ≤ k^((r+1)*2) := pw
      _ = (k^(r+1))^2 := pow_mul k (r+1) 2
  · intro hole r hr
    obtain ⟨K,hK⟩ := hole r hr
    refine ⟨max K 1,fun k hk => ?_⟩
    obtain ⟨m,cap,large⟩ := hK k ((le_max_left _ _).trans hk)
    have kpos := (le_max_right K 1).trans hk
    have root : 2^m ≤ k := by
      apply (Nat.pow_le_pow_iff_left (by omega : 2*r≠0)).mp
      calc
        (2^m)^(2*r) = (4^m)^r := by
          have swap : (2^m)^2 = 4^m := calc
            _ = (2 : ℕ)^(m*2) := (pow_mul 2 m 2).symm
            _ = 2^(2*m) := by rw [Nat.mul_comm m 2]
            _ = (2^2)^m := pow_mul 2 2 m
          exact (pow_mul (2^m) 2 r).trans (congrArg (fun z : ℕ => z^r) swap)
        _ ≤ k^(r+1) := cap
        _ ≤ k^(2*r) := Nat.pow_le_pow_right kpos (by omega)
    have hb := (cumulative h m).2
    have hit : k < cutoff A (4^m) := by omega
    exact (Nat.pow_le_pow_left ((cutoff_property h _ _).mp hit) r).trans cap

def prefixSum (A : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, A i

def prefixes (A : ℕ → ℕ) (X : ℕ) := (range (cutoff A X + 1)).image (prefixSum A)

private lemma prefix_block (A : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum A a + block A a b = prefixSum A (b+1) := by
  rw [block,←Ico_add_one_right_eq_Icc]
  exact sum_range_add_sum_Ico _ (by omega)

/-- Holes can be tested as disjoint translates of the prefix-sum set. -/
theorem holes_as_translates {A : ℕ → ℕ} (h : IsGoodFor A 1) (X : ℕ) :
    holes A X = (Ioc X (2*X)).filter (fun v =>
      Disjoint (prefixes A X) ((prefixes A X).image (fun z => z+v))) := by
  have mono : StrictMono (prefixSum A) := strictMono_nat_of_lt_succ fun j => by
    have := index_bound h j; simp [prefixSum,sum_range_succ]; omega
  ext v
  simp only [holes,mem_filter]
  apply and_congr_right
  intro hv
  have lo := (mem_Ioc.mp hv).1
  rw [Finset.disjoint_left]
  constructor
  · intro no z hz hshift
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hp,iadd⟩ := mem_image.mp hshift
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hij : i<j := mono.lt_iff_lt.mp (by omega)
    have hiB := mem_range.mp hi
    have hjB := mem_range.mp hj
    have ab : i ≤ j-1 := by omega
    have eq := prefix_block A ab
    rw [show j-1+1=j by omega] at eq
    have hb := (cutoff_property h X (j-1)).mp (by omega)
    have ij : i < j-1 := by
      by_contra! hn
      have he : i=j-1 := by omega
      rw [he] at eq iadd
      simp [block] at eq
      omega
    exact no ⟨i,j-1,ij,hb,by omega⟩
  · rintro dis ⟨a,b,ab,hb,eq⟩
    have hb' := (cutoff_property h X _).mpr hb
    have right : prefixSum A (b+1) ∈ prefixes A X := mem_image.mpr ⟨b+1,mem_range.mpr (by omega),rfl⟩
    have left : prefixSum A a ∈ prefixes A X := mem_image.mpr ⟨a,mem_range.mpr (by omega),rfl⟩
    exact dis right (mem_image.mpr ⟨_,left,eq ▸ prefix_block A ab.le⟩)

private lemma linear_product (a l : ℕ) :
    2*block (fun i => i+1) a (a+l) = (l+1)*(2*a+l+2) := by
  induction l with
  | zero => simp [block]; omega
  | succ l ih =>
    change 2*(∑ i ∈ Icc a (a+(l+1)), (i+1)) = _
    rw [←Nat.add_assoc,sum_Icc_succ_top (by omega)]
    change 2*(block (fun i => i+1) a (a+l) + (a+l+1+1)) = _
    nlinarith

private lemma linear_holes (X n : ℕ) (hnX : X<n) (hn2 : n≤2*X) :
    n ∈ holes (fun i => i+1) X ↔ ∃ t : ℕ, n=2^t := by
  constructor
  · intro hh
    have no := (mem_filter.mp hh).2
    let s := n.factorization 2
    let d := n / 2^s
    have fac : 2^s*d=n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have oddD : ¬2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n≠0)
    have dpos : 0<d := Nat.ordCompl_pos _ (by omega : n≠0)
    by_cases one : d=1
    · exact ⟨s,by simpa [one] using fac.symm⟩
    have realizable (x y : ℕ) (x2 : 2 ≤ x) (xy : x < y) (par : x%2 ≠ y%2)
        (prod : x*y=2*n) : False := by
      let a := (y-x-1)/2
      let b := a+(x-1)
      have rel : 2*a+(x-1)+2 = y := by dsimp [a]; omega
      have sum := linear_product a (x-1)
      rw [rel,show x-1+1=x by omega,prod] at sum
      have hsum : block (fun i => i+1) a b=n := by dsimp [b]; omega
      have ab : a<b := by dsimp [b]; omega
      have two := two_terms (A := fun i => i+1) (a := a) (b := b)
        (by omega : a≤b-1) (by omega : b-1<b) le_rfl
      change (b-1+1)+(b+1) ≤ block (fun i => i+1) a b at two
      exact no ⟨a,b,ab,by change b+1 ≤ X; omega,hsum⟩
    let t := 2^(s+1)
    have ht : t=2*2^s := pow_succ' 2 s
    have pos : 0<2^s := pow_pos (by decide) _
    have pr : d*t=2*n := by rw [ht,←fac]; ring
    have par : d%2 ≠ t%2 := by omega
    rcases lt_trichotomy d t with hlt|he|hlt
    · exact (realizable d t (by omega) hlt par pr).elim
    · omega
    · exact (realizable t d (by omega) hlt par.symm (by rwa [Nat.mul_comm])).elim
  · rintro ⟨t,rfl⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnX,hn2⟩,?_⟩
    rintro ⟨a,b,ab,_,eq⟩
    let l := b-a
    have bl : b=a+l := by dsimp [l]; omega
    have id := linear_product a l
    rw [←bl,eq,←pow_succ'] at id
    have evenfactor (c : ℕ) (hc : 1<c) (hd : c ∣ 2^(t+1)) : 2 ∣ c := by
      obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      apply dvd_pow_self
      rintro rfl; simp at hc
    have lpos : 0<l := by dsimp [l]; omega
    have ldiv : 2 ∣ l+1 := evenfactor _ (by omega) (id.symm ▸ dvd_mul_right _ _)
    have rdiv : 2 ∣ 2*a+l+2 := evenfactor _ (by omega) (id.symm ▸ dvd_mul_left _ _)
    omega

/-- For consecutive integers every dyadic window has exactly one hole.
Strict increase by itself therefore gives no growing lower bound for the budget. -/
theorem linear_dyadic_holes (j : ℕ) :
    holes (fun i => i+1) (2^j) = {2^(j+1)} := by
  ext n
  simp only [mem_singleton]
  constructor
  · intro hn
    have win := mem_Ioc.mp (mem_filter.mp hn).1
    obtain ⟨t,rfl⟩ := (linear_holes _ _ win.1 win.2).mp hn
    have low := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp win.1
    have hi := win.2
    rw [←pow_succ'] at hi
    have high := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hi
    congr 1; omega
  · rintro rfl
    have pos : 0<2^j := pow_pos (by decide) _
    exact (linear_holes _ _ (by rw [pow_succ']; omega) (by rw [pow_succ'])).mpr ⟨_,rfl⟩

#print axioms term_iff
#print axioms prefix_step
#print axioms counts
#print axioms cumulative
#print axioms growth_iff_holes
#print axioms holes_as_translates
#print axioms linear_dyadic_holes
end
end MacMahonDoubling
