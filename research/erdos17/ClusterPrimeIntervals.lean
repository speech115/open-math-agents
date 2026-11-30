import Mathlib

/-!
# First prime-pair witnesses and gaps between their intervals

This concerns H2 of the first Left to Solve reduction of Erdős problem 17.
Only differences which occur between two primes enter the construction.
-/

namespace ClusterPrimeIntervals

def Pair (n r : ℕ) : Prop := r.Prime ∧ (n+r).Prime

/-- A representable even difference has no witness ending at or below x. -/
def Active (x n : ℕ) : Prop :=
  Even n ∧ n+9 ≤ x ∧ (∃ r, Pair n r) ∧ ∀ r, Pair n r → x < n+r

def Gap (x : ℕ) : Prop := ¬ ∃ n, Active x n

def Window : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → (∀ k, Even (a k)) →
    (∀ k, ∃ r, Pair (a k) r ∧ a (k+1)+9 ≤ a k+r ∧ a k+r < a (k+2)+9) →
    ∃ k r, Pair (a k) r ∧ a k+r < a (k+1)+9

/-- A gap above the first term already blocks the entire proposed chain. -/
theorem stops_at_gap {x : ℕ} (hx : Gap x) {a : ℕ → ℕ} (ha : StrictMono a)
    (he : ∀ k, Even (a k)) (hstart : a 0+9 ≤ x)
    (hpairs : ∀ k, ∃ r, Pair (a k) r) :
    ∃ k r, Pair (a k) r ∧ a k+r < a (k+1)+9 := by
  classical
  have cross : ∃ k, x < a k+9 := ⟨x,by have hle : x ≤ a x := ha.id_le x; omega⟩
  have hc := Nat.find_spec cross
  have hn : Nat.find cross ≠ 0 := by intro h; rw [h] at hc; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have left := Nat.find_min cross (show k < Nat.find cross by omega)
  rw [hk] at hc
  by_contra! h
  apply hx
  exact ⟨a k,he k,by omega,hpairs k,fun r hr => lt_of_lt_of_le hc (h k r hr)⟩

/-- If intervals cover a tail, their least active differences give a strictly
increasing sequence. Every next starting point is reached by the previous witness. -/
theorem covering_chain {b : ℕ} (cover : ∀ x ≥ b, ∃ n, Active x n) :
    ∃ a u : ℕ → ℕ, StrictMono a ∧ (∀ k, Even (a k)) ∧
      (∀ k, ∃ r, Pair (a k) r ∧ a k+r=u k) ∧
      (∀ k, a (k+1)+9 ≤ u k) ∧ (∀ k r, Pair (a k) r → u k ≤ a k+r) := by
  classical
  let P := {x : ℕ // b ≤ x}
  let n (x : P) := Nat.find (cover x x.2)
  have active (x : P) : Active x (n x) := Nat.find_spec (cover x x.2)
  let first (x : P) := Nat.find (active x).2.2.1
  have good (x : P) : Pair (n x) (first x) := Nat.find_spec (active x).2.2.1
  let next (x : P) : P := ⟨n x+first x,x.2.trans ((active x).2.2.2 _ (good x)).le⟩
  have inc (x : P) : n x < n (next x) := by
    by_contra! bad
    rcases lt_or_eq_of_le bad with lt | eq
    · have h := active (next x)
      apply Nat.find_min (cover x x.2) lt
      exact ⟨h.1,by have := (active x).2.1; omega,h.2.2.1,fun r hr =>
        ((active x).2.2.2 _ (good x)).trans (h.2.2.2 r hr)⟩
    · have upper := (active (next x)).2.2.2 (first x) (eq.symm ▸ good x)
      change n x + first x < n (next x) + first x at upper
      omega
  let x (k : ℕ) := next^[k] ⟨b,le_rfl⟩
  have step (k) : x (k+1) = next (x k) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun k => n (x k),fun k => (next (x k)).val,
    strictMono_nat_of_lt_succ (fun k => (step k).symm ▸ inc (x k)),
    fun k => (active (x k)).1,fun k => ⟨_,good _,rfl⟩,?_,?_⟩
  · intro k
    simpa only [step k] using (active (next (x k))).2.1
  · intro k r hr
    exact Nat.add_le_add_left (Nat.find_min' (active (x k)).2.2.1 hr) _

-- Packing argument by @desenyon, merged reduction Erdos17.erdos_17.R1 (Apache-2.0).
/-- Skip to the last term still lying nine below the current witness. After
this jump, the witness lies below the next retained term plus nine. -/
private theorem pack_chain (a u : ℕ → ℕ) (ha : StrictMono a)
    (hgap : ∀ k, a (k + 1) + 9 ≤ u k) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ k,
      a (j (k + 1)) + 9 ≤ u (j k) ∧ u (j k) < a (j (k + 2)) + 9 := by
  classical
  have hex (i : ℕ) : ∃ m, u i < a m + 9 := by
    refine ⟨u i, ?_⟩
    have h : u i ≤ a (u i) := ha.id_le _
    omega
  let jump (i : ℕ) := Nat.find (hex i) - 1
  have hindex (i : ℕ) : i + 1 < Nat.find (hex i) := by
    by_contra! hle
    have hu := Nat.find_spec (hex i)
    have hmono := ha.monotone hle
    have hbound := hgap i
    omega
  have hlt (i : ℕ) : i < jump i := by
    dsimp [jump]
    have := hindex i
    omega
  have hleft (i : ℕ) : a (jump i) + 9 ≤ u i := by
    apply le_of_not_gt (Nat.find_min (hex i) ?_)
    dsimp [jump]
    have := hindex i
    omega
  have hright (i : ℕ) : u i < a (jump i + 1) + 9 := by
    have heq : jump i + 1 = Nat.find (hex i) := by
      dsimp [jump]
      have := hindex i
      omega
    rw [heq]
    exact Nat.find_spec (hex i)
  let j : ℕ → ℕ := fun k => jump^[k] 0
  have hj (k : ℕ) : j (k + 1) = jump (j k) := Function.iterate_succ_apply' _ _ _
  have hinc (k : ℕ) : j k < j (k + 1) := by rw [hj]; exact hlt _
  refine ⟨j, strictMono_nat_of_lt_succ hinc, fun k => ⟨hj k ▸ hleft _, ?_⟩⟩
  have h := hright (j k)
  rw [← hj] at h
  exact lt_of_lt_of_le h (Nat.add_le_add_right (ha.monotone (hinc (k + 1))) 9)

/-- Exact characterization of the sparse-window assertion without requiring
a prime-pair witness for every even difference. -/
theorem window_iff_unbounded_gaps : Window ↔ ∀ b, ∃ x≥b, Gap x := by
  classical
  constructor
  · intro win
    by_contra! h
    obtain ⟨b, hb⟩ := h
    have cov (x) (hx : b≤x) : ∃ n, Active x n := by simpa [Gap] using hb x hx
    obtain ⟨a,u,ha,he,hp,hreach,hmin⟩ := covering_chain cov
    obtain ⟨j,hj,hw⟩ := pack_chain a u ha hreach
    obtain ⟨k,r,hr,lt⟩ := win (a ∘ j) (ha.comp hj) (fun k => he _) (fun k => by
      obtain ⟨r,hr,eq⟩ := hp (j k)
      exact ⟨r,hr,(hw k).1.trans_eq eq.symm,eq.trans_lt (hw k).2⟩)
    exact lt.not_ge ((hw k).1.trans (hmin _ _ hr))
  · intro gaps a ha he hw
    obtain ⟨x,hx,hgap⟩ := gaps (a 0+9)
    exact stops_at_gap hgap ha he hx (fun k => (hw k).imp (fun _ h => h.1))

/-- The cluster-prime condition restricted to differences represented somewhere. -/
def RelativeCluster (p : ℕ) : Prop :=
  p.Prime ∧ ∀ n, Even n → n+3 ≤ p → (∃ r, Pair n r) → ∃ r, Pair n r ∧ n+r ≤ p

theorem relative_gap {p : ℕ} (hp : RelativeCluster p) : Gap p := by
  rintro ⟨n,hn,h9,ex,missing⟩
  obtain ⟨r,hr,h⟩ := hp.2 n hn (by omega) ex
  exact (missing r hr).not_ge h

/-- Round an uncovered integer down to its last prime. Newly relevant odd
deficits below nine are exactly three, five and seven. -/
theorem gap_to_relative {b x : ℕ} (hb : b.Prime) (hx : b≤x) (gap : Gap x) :
    ∃ p ≥ b, RelativeCluster p := by
  classical
  let S := (Finset.range (x+1)).filter Nat.Prime
  have mem {q} : q∈S ↔ q≤x ∧ q.Prime := by simp [S]
  have hne : S.Nonempty := ⟨b,mem.mpr ⟨hx,hb⟩⟩
  let p := S.max' hne
  have best {q} (h : q∈S) : q≤p := Finset.le_max' _ _ h
  have ps : p≤x ∧ p.Prime := mem.mp (Finset.max'_mem S hne)
  refine ⟨p,best (mem.mpr ⟨hx,hb⟩),ps.2,?_⟩
  intro n hn h3 ex
  by_cases h9 : n+9 ≤ x
  · by_contra! bad
    apply gap
    refine ⟨n, hn,h9,ex,?_⟩
    intro r hr
    by_contra! bound
    exact (bad r hr).not_ge (best (mem.mpr ⟨bound,hr.2⟩))
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨j,hj⟩ := ps.2.odd_of_ne_two (by omega)
    have dif : p=n+3 ∨ p=n+5 ∨ p=n+7 := by omega
    rcases dif with h | h | h
    · exact ⟨3,by norm_num [Pair,←h,ps.2],h.ge⟩
    · exact ⟨5,by norm_num [Pair,←h,ps.2],h.ge⟩
    · exact ⟨7,by norm_num [Pair,←h,ps.2],h.ge⟩

theorem window_iff_relative_clusters : Window ↔ ∀ b, ∃ p≥b, RelativeCluster p := by
  rw [window_iff_unbounded_gaps]
  constructor
  · intro gaps b
    obtain ⟨q,hb,hq⟩ := Nat.exists_infinite_primes b
    obtain ⟨x,hx,hg⟩ := gaps q
    obtain ⟨p,hp,h⟩ := gap_to_relative hq hx hg
    exact ⟨p,hb.trans hp,h⟩
  · intro clusters b
    obtain ⟨p,hp,h⟩ := clusters b
    exact ⟨p,hp,relative_gap h⟩

/-- The literal H2 of the merged first reduction, with its original conjunctions. -/
theorem original_iff_relative_clusters :
    (∀ a : ℕ → ℕ, StrictMono a → (∀ k, Even (a k)) →
    (∀ k, ∃ r : ℕ, r.Prime ∧ (a k + r).Prime ∧
      a (k + 1) + 9 ≤ a k + r ∧ a k + r < a (k + 2) + 9) →
    ∃ k r : ℕ, r.Prime ∧ (a k + r).Prime ∧ a k + r < a (k + 1) + 9) ↔ ∀ b, ∃ p≥b, RelativeCluster p := by
  rw [← window_iff_relative_clusters]
  constructor
  · intro h a ha he hw
    obtain ⟨k,r,hr,hp,hlt⟩ := h a ha he (fun k => by
      obtain ⟨r,⟨hr,hp⟩,lo,hi⟩ := hw k
      exact ⟨r,hr,hp,lo,hi⟩)
    exact ⟨k,r,⟨hr,hp⟩,hlt⟩
  · intro h a ha he hw
    obtain ⟨k,r,⟨hr,hp⟩,hlt⟩ := h a ha he (fun k => by
      obtain ⟨r,hr,hp,lo,hi⟩ := hw k
      exact ⟨r,⟨hr,hp⟩,lo,hi⟩)
    exact ⟨k,r,hr,hp,hlt⟩

#print axioms original_iff_relative_clusters
#print axioms window_iff_unbounded_gaps
#print axioms window_iff_relative_clusters
end ClusterPrimeIntervals
