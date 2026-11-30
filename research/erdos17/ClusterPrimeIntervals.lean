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


private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def primeFlag (n : ℕ) : Bool :=
  decide (2≤n ∧ n≤9931) && (smallPrimes.contains n || decide (n.gcd 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 = 1))

private theorem primeFlag_sound {n : ℕ} (h : primeFlag n = true) : n.Prime := by
  obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hle⟩ := of_decide_eq_true hb
  rcases Bool.or_eq_true_iff.mp hs with mem | cop
  · have hall : smallPrimes.all (fun k => decide k.Prime) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall n (List.contains_iff_mem.mp mem))
  · by_contra bad
    have sq := Nat.minFac_sq_le_self (by omega) bad
    have bound : n.minFac ≤ 99 := by nlinarith
    have prime := Nat.minFac_prime (show n≠1 by omega)
    have d : n.minFac ∣ Nat.factorial 99 := Nat.dvd_factorial prime.pos bound
    have f : Nat.factorial 99 = 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 := by decide +kernel
    rw [f] at d
    exact prime.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 from of_decide_eq_true cop) (Nat.minFac_dvd n) d)

/-- Each byte stores a lower-prime witness for one even difference. -/
private def checkBlock (base len packed : ℕ) : Bool :=
  (List.range len).all fun j =>
    let r := (packed >>> (8*j)) % 256
    primeFlag r && primeFlag (2*(base+j)+r)

private theorem checked_pair {p base j : ℕ} (h : checkBlock base (min 64 (4965-base)) p = true)
    (hj : j < min 64 (4965-base)) :
    ∃ r, Pair (2*(base+j)) r ∧ 2*(base+j)+r ≤ 9931 := by
  have step := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  obtain ⟨hr,hq⟩ := Bool.and_eq_true_iff.mp step
  exact ⟨_,⟨primeFlag_sound hr,primeFlag_sound hq⟩,(of_decide_eq_true (Bool.and_eq_true_iff.mp hq).1).2⟩

private def blocks : Array ℕ := #[
  0x50305070d0b0d1303050303050303050305070d0305070305030507030305030507030305070305070305030305030507030305070305030305030305030302,
  0x305070305071d0b0303050703050303050305070d0b0d0305071f0b0d030305030305070b0b030305070305070305030507030507030305070b0b0303050703,
  0x703050305070305070305071f0305070305030305070b0b0305070305071f0b0d1f03050303050305070d0b0d13030507170b03030503050703030507030507,
  0xb0d03050703050305070d03050305070d030507110b0d03050303050305070d0305070305030507030305070b0b030305070b0b0305071303050305070d0305,
  0x305070b0b030507130b0d03030503050703050703030507030507030507170b03050703030507030507030507170b0305070305071f0b0d1f1113030305070b,
  0x305070d03050305070305071303050305070305070305072b030507110b03050713030507110b0305071303050703050305070d0b0d03030507030507030503,
  0xd1311132b03050303050305070d0b0d1303050303050305070d0b0d13030507170b030305030305070b0b030305070b0b0d030507170b030507130b0d250305,
  0xb0b0303050703050305070d0b0d0305070305071f03050703050703050305070d0b0d1303050703050703050305070d030507110b0305071303050305070d0b,
  0x30305070b0b0d11111317170305070305070305072b03050703050703050303050305070d0b0d131113030507030305070b0b030305070b0b03050703030507,
  0x5030305070b0b0d1111130305071d0b030507130b0d0305070303050703050703050305070d0b0d0305071f0305070305070305071d0b03050713030507110b,
  0x30507170b030507130b0d2b1113030507250305070305070305071d0b0d35111329171f2f1d1f3529030507030305070b0b0d03050303050305070303050703,
  0x130b0d0305071f030507110b0d0305071d0b0d0305070305030305030305070b0b030507130b0d0305070303050305070d03050703050303050305070d0b0d13,
  0x5030507030507130b0d4311131f0305071d0b0305070303050703050303050703050305070d0b0d1303050305070d03050305070d0305070305030507030507,
  0xb0d030305030507030507130b0d3d11130305070305070305070305074f030507110b030305070b0b0d030507170b0303050305070d0b0d13111325171d0303,
  0xd111113030507030507030507290b0d030507350b030305030305030507030507130b0d1f030507170b0d1d1103050743030507110b0d0305071d0b03050713,
  0x7130b0d1f030507170b030305070b0b03050703050725030503030503050703050713030507030507170b0d1d11132917030305070b0b0d1111030305070b0b,
  0x507250b0d2b11130305073d030507110b030305030507030305070b0b0d1111030305070b0b0d030507170b030305030305070b0b0d0305070305071d0b0305,
  0x70b0b0d0305030507030507030507250305030305070b0b0d11110305071f0305030305070b0b0d11110305071f03050703050305070d0b0d1311131f171d03,
  0x70d0b0d13030507030507030507470b0d0305070305030507030305030507030507130b0d25030507030503050703030507030507110b0d1711131d17030305,
  0x3b170305070303050703050305070d030507110b030507130b0d251113030507250b0d2b11133d172b43030503050703050713030507110b0d03050703050305,
  0x303050305070305070305071f0305030305070b0b030507130b0d1f030507170b0d03050305070d030507110b0d1711030305070b0b0d030507170b0d1d1113,
  0x507170b0d1d11030305030507030305070b0b0d030507170b030507130b0d2503050305070d030507110b030305070b0b0305070303050305070d0305070305,
  0xb0d13030507170b0d030507350b030507130305070305070305071d0b03050713030507110b0d17111303050305070305071303050703050305070d0b0d1303,
  0xd0b0d0305070305071f0b0d0305072b03050305070d0b0d1303050305070d030507110b030305070b0b0d1111131717251d1d0303050703050703050305070d,
  0x507170b0d0305030507030507130b0d0303050305070d0b0d1311133d171d1f030507290b0d2911030305070b0b030507130b0d2b11131f0305070305030507,
  0x305070305030507030507030507030305070b0b0d1111131717491d1d030507250b0d030305030305070b0b0d11111317170305071f03050305070d03050703,
  0x305070d030507110b0d1711030507250b0d1f1113250305070305073b0b0d2911030305070b0b0d1111030305070b0b030305070b0b0d03050305070d0b0d03,
  0xb030305070b0b030507130b0d030305070b0b030507030305070305030305070b0b0305070305071f0b0d03050725030507110b0d1711131d17030305030305,
  0x110b030507130305030507030507130b0d2b0305030305070b0b0d030507170b0d1d11030507030507030507250305070305030507030507130b0d1f03050717,
  0xd0b0d13030507170b030305070b0b0d11111303050703050305070d0b0d13030507170b03030507030507110b0d1711131d170305070305070305072b030507,
  0x170305071f0b0d2511132b03050305070d0b0d0303050703050303050703050305070d0b0d1311130305071f03050305070d0b0d13030507170b030305030507,
  0x507030305070b0b0d0305070305071d0b0d2911030507030305070b0b0d1111131717030507030305070305070305030305070b0b0d030507170b0d1d111335,
  0x70b0b03030507030507110b030507130b0d1f11131f17290305072b0b0d4311130303050305070d0b0d130305070305030305070b0b0d11110305071f0b0d03,
  0x72b030507110b030305070b0b030507130b0d2511131f1725251d1f0305073d030507030507170b030305070b0b03030507030507110b030305070b0b030305,
  0x305070b0b0d1111130305070305070305030507030507130b0d1f1113030305070b0b0d030507170b0d030507030507290b0d2f11130305073b0b0305070305,
  0x1f11130305070305070305073d030507110b0d17110305070305071f0b0d030305070b0b0d11111317173d0305030305030507030507130b0d1f030507170b03,
  0x11130305030507030305070b0b0d1111130305071d0b0d030507290b0d0305070305073b0b030507030507030305070305030305070b0b0d11110305071f0b0d,
  0x290b030507130b0d1f11131f1729251d1f030507430b0d3d03050305070d0b0d0303050703050303050305070d0b0d1311131f171d03050725030507110b0d17,
  0x305070305071f0b0d1f0305030305070b0b0305070305071f0305070305030305070b0b0d030507170b030507030507250b0d1f030507170b0d030507030507,
  0x1d030507030507030507030305070b0b0d03050703050305070d0b0d1311130305071f030507110b0d0305071d0b0d3511030305070b0b030305070305030507,
  0x65111329172503050303050305070d0b0d1311130305071f0b0d0305072b030507110b0305071303050305070d0b0d130305070305071d0b0d2f111329171f2f,
  0x7290b0d2911132f171f351d1f03050305070d0b0d13030507170b030507130b0d2b0305070305070305073b0b0d291103030507030507110b0d0305071d0b0d,
  0x5030305070b0b0d111113030503030507030507110b0d1711131d17030507030305030507030507130b0d030305030507030507130305070305070305070305,
  0xb0b0d1111030507250b0d1f11132517292b1d1f3d030507290b0305071303050305070305070305072b0b0d1f111325171f2b0305030507030305070b0b0d03,
  0x2b171d1f1d1f0305070303050305070d0b0d13111343030507030507290b030507130305030507030507130b0d2b030507170b03030503030503050703030507,
  0xb0d2911030305070b0b0303050703050305070303050703050305070d0b0d0305070305071f0305070305070305071d0b0305071303050305070d0b0d131113,
  0x17111303050305070d0b0d1311132b030507030507470b0d2911132f171f351d030507250b0d2b030507170b0d03050305070d0b0d1311132503050703050795,
  0x1f030507110b030305070b0b03050713030507110b0d0305071d0b030305070b0b0305070305070305071f0b0d25030507030503050703050713030507110b0d,
  0x703030507030507030507170b030507130b0d1f1113030507250305030507030507130305030305070b0b0d11111317171f0305072f0b030507130b0d030507,
  0x171f0305073d030507110b03050703050703050703030507030507110b0305070305071f030507030507030507030507290b030305070b0b0d030507170b0305,
  0x305071f030507110b0d1711131d1743351d1f0305072f0b0305071303050305070d0b0d131113030305070b0b0d1111131717030507030507250b0d2b111349,
  0x507030507110b0d17110305071f0b0d1f11130305072b0b0d0305073d030507110b0d171113030503050703030507030507110b0303050305070d0b0d131113,
  0xb0b030305070b0b0d1111030305070b0b0d11111317172b03050305070d0b0d13030507170b030507030305070b0b030305070b0b030507030507250b0d0303,
  0x703050305070d030507110b0d1711030507250b0d03030507030507030507170b0d1d110305071f03050303050305070d0b0d1311131f0305071d0b03030507,
  0x50305070d0b0d0305073d030507030507170b0d0305030507030507130305070305070305030507030305070b0b030305070b0b0d1111131717251d1d1f0305,
  0xb0d1f111303050725030507110b0d1711131d1703030507030507110b0d030507030507530b0d2911132f171f0305073b0b030507130b0d0305071f0b0d2503,
  0x30507130b0d43030507170b0d1d11132f1749291d1f030507030503050703050713030507110b0305070303050305070d0b0d130305070305071d0b03050713,
  0xb0d29110305070305071f0b0d251113030507430b0d4911133d172b030507490b0d4f1113030305070b0b0d1111030305070b0b030507130b0d030305070b0b,
  0xb0b0303050703050305070d0305070305070305071d0b03050713030507110b0303050703050305070d0b0d13111303030507030507110b0d17111303050735,
  0x305071303050305070d0b0d1311132b03050703050305070d0b0d1311130305071f0b0d2503050305070d0b0d0303050703050703050305070d0b0d03030507,
  0xb0d47111347171f03050305070d0b0d1311133d171d1f1d1f0303050305070d0b0d0305073d0b0d1f0305030507030507130b0d7f03050305070d0305030507,
  0x30503050703050713030507110b0d030507030507290b0d2911130305030305030507030507130b0d1f030507170b0d030507290b0d0305070305070305073b,
  0x71d0b030507030507250b0d1f030507170b0d1d11132917030507030305070b0b0d1111030507610b0d1f11132517292b1d1f0305077f0b0d030305070b0b0d,
  0x13030507250b0d0305073d0305030507030507130b0d49030507170b0d1d11132917610305070305070305073b0b03050713030503030507030507110b0d0305,
  0xb0d0305070305073d0b0d4303050303050305070d0b0d130305030507030507130b0d2b11131f0305070305030305070b0b030305070b0b030507130b0d2511,
  0x4303050305070d0b0d0303050703050305070d0b0d1311131f171d1f1d1f030305070b0b03050713030507030507170b030507130b0d1f11131f17290305072b,
  0x725030507110b030507130b0d3d11131f0305030305070b0b0305070305071f030507110b0d0305071d0b0d2911132917252f1d1f352f0305070305073d0b0d,
  0x5072b03050703050305070d03050305070d030507030507170b0d1d110305070305071f0b0d0303050305070d0b0d13030507170b030305070b0b0d11110305,
  0x7030507110b030305070b0b0d03050305070d0b0d1311132503050305070d0b0d1311130305071f0305070305070305030507030507130b0d03050703050703,
  0x507110b0d0305071d0b030507130305030507030507130b0d2b11131f171f251d1f030507030507490b0d3d1113430305030305070b0b0d030507170b030305,
  0x5074f0b0d3d11134317250305074f030507110b030507030305070b0b0d030507170b0d1d11030305030507030305070b0b0d1111131717251d1d0303050703,
  0x71d0b0d03050703050305070d0b0d0305070305071f030507110b0d0305030507030507130b0d250305030507030507130b0d3d11130305070305072b0b0d03,
  0x70303050305070d0b0d1303050305070d030507110b0d171113030507350b0303050305070d0b0d131113250305071d0b0d2911030305070b0b0d0305070305,
  0x305070305030305070b0b0d1111131717030305030305070b0b03030507030507110b0305070305070305071f0b0d250305070305071d0b0d29111329170305,
  0x305071f0b0d25030507170b0d1d11132f173d291d1f2f3d2503050305070d030507030507170b0d030507590b030507130b0d250305070305071d0b0d030507,
  0x7130b0d030305070b0b0d11111317170305071f030507110b030305070b0b0d1111030507250b0d0305070305072b0b0d030305070305030507030507130b0d,
  0x30507030507110b0d03050703050305070d0b0d0305070305071f030507110b0d0305030507030507130b0d030305070b0b0d11111303050703050305070305,
  0x3030507030507110b0d17110305070305071f0b0d2503050305070d0b0d0305073d0b0d03
]

private def checkedAll : Bool :=
  (List.range 78).all fun k =>
    checkBlock (64*k) (min 64 (4965-64*k)) (blocks[k]!)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem certificate : checkedAll = true := by decide +kernel

/-- All even differences through 9928 occur between two primes at most 9931. -/
theorem finite_cover (n : ℕ) (hn : Even n) (hle : n+3 ≤ 9931) :
    ∃ r, Pair n r ∧ n+r ≤ 9931 := by
  obtain ⟨i,hi⟩ := hn
  have h := checked_pair (List.all_eq_true.mp certificate (i/64)
    (List.mem_range.mpr (by omega))) (j:=i%64) (by omega)
  simpa only [show 2*(64*(i/64)+i%64)=n by omega] using h

/-- The no-short-witness conclusion already fails on a bounded prefix, even
when no assumption is made on the later availability of prime pairs. -/
theorem finite_start {a : ℕ → ℕ} (ha : StrictMono a) (he : ∀ k, Even (a k))
    (hstart : a 0 ≤ 9928) : ∃ k r, a k ≤ 9928 ∧ Pair (a k) r ∧
      a k+r ≤ 9931 ∧ a k+r < a (k+1)+9 := by
  classical
  have ex : ∃ k, 9928 < a k := ⟨9929,by have h : 9929 ≤ a 9929 := ha.id_le _; omega⟩
  have big := Nat.find_spec ex
  have ne : Nat.find ex ≠ 0 := by intro h; rw [h] at big; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have small := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk] at big
  change 9928 < a (k+1) at big
  obtain ⟨r,hr,cap⟩ := finite_cover (a k) (he k) (by omega)
  exact ⟨k,r,by omega,hr,cap,by omega⟩

#print axioms finite_cover
#print axioms finite_start
#print axioms original_iff_relative_clusters
#print axioms window_iff_unbounded_gaps
#print axioms window_iff_relative_clusters
end ClusterPrimeIntervals
