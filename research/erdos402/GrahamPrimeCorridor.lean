import Mathlib

/-! A certificate for the paired prime intervals in the finite part of Erdős 402.
The kernel searches for witnesses, verifies their primality using one fixed LCM,
and checks the whole interval that each pair covers. -/
namespace GrahamPrimeCorridor
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def sieveModulus : ℕ := 10707425110215130822687162625499526143895943308157877133970177950089946916797401303333033144468742117000515266929977873068282379473934711736507889668873032155047628458704362757087893656003388283381131573877492331744938382761446045868047389159657635823147986698056351448677688770361911974204779623304598595670072866111970510695025107364514163838830961373553144169352196106626646757258431291874909013306296040651127367434475200533663437504287374088713087282824047477170026413442173757775153613071640771935232352813809834811472264326244907835598916963701292370610355061977255903939207220808147829548496704822765758457481998691636346427307026343193900594810403271965590122005272517391044286518002455403811409132834075977914138580653751615342179701732742644614494859247903478848760648153891864775475667106608005296808061506332430594175443098789290911185372070597076288565609721615846435995340308290929180158594945683559265969898901993793110465652580472668741934127735948601738278927505299635414444764629651108673477365567788875836882121750149699221273592711250310046873525021167422860935742424691975635391290323052363827674501086301938190420016404930970025437156205197485042662240355373831353870477614019299042508986891573372657262645143536132156617663201848302125251949321390828101971440137053598627701578703824361399246231351547100429350685744357709313556567661780201007199779853896239191439574546904678021839231568086617338041691786077175338211332197836852977949937291140892424576088854433310161478293089400185600000

private def allDivisors : ℕ → Bool
  | 0 => true
  | k+1 => sieveModulus % (k+1) == 0 && allDivisors k

private theorem divides_modulus (k : ℕ) (hk : allDivisors k = true) :
    ∀ d : ℕ, 0 < d → d ≤ k → d ∣ sieveModulus := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [allDivisors, Bool.and_eq_true, beq_iff_eq] at hk
    intro d hd hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Nat.dvd_of_mod_eq_zero hk.1
    · exact ih hk.2 d hd (by omega)

private theorem checkedModulus : allDivisors 3500 = true := by decide +kernel

private def isPrime (x : ℕ) : Bool :=
  1 < x && x ≤ 3500^2 && Nat.gcd x sieveModulus == 1

private theorem prime_sound {x : ℕ} (hx : isPrime x = true) : x.Prime := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hc
  have hm := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  have hb : x.minFac ≤ 3500 := by nlinarith [hx.1.2]
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (divides_modulus 3500 checkedModulus x.minFac (by omega) hb)
  rw [hx.2] at hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

private def Witness (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧
    max (p-n) (n/2+1) ≤ q ∧ q ≤ n

private def Span (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → Witness n

private theorem interval {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : b < p) (h2 : p < 2*a) (h3 : (2*b-p)^2 ≤ a)
    (h4 : p-a ≤ q) (h5 : b/2+1 ≤ q) (h6 : q ≤ a) : Span a (b+1) := by
  intro n hn hn'
  have hpow := Nat.pow_le_pow_left (by omega : 2*n-p ≤ 2*b-p) 2
  exact ⟨p,q,hp,hq,by omega,by omega,by omega,max_le (by omega) (by omega),by omega⟩

private theorem join {a b c : ℕ} (u : Span a b) (v : Span b c) : Span a c := by
  intro n h h'
  by_cases hb : n < b
  · exact u n h hb
  · exact v n (by omega) h'

private def good (a b p q : ℕ) : Bool :=
  isPrime p && isPrime q && b < p && p < 2*a && (2*b-p)^2 ≤ a &&
    p-a ≤ q && b/2+1 ≤ q && q ≤ a

private theorem good_span {a b p q : ℕ} (h : good a b p q = true) : Span a (b+1) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  exact interval (prime_sound hp) (prime_sound hq) h1 h2 h3 h4 h5 h6

private def endpoint (a p q : ℕ) : ℕ :=
  min (p-1) (min (2*q-1) ((p+Nat.sqrt a)/2))

-- The search only proposes witnesses. The geometric and primality checks decide
-- whether the interval can be used, so no prime-gap assumption enters the proof.
private def previous : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => if Nat.gcd x sieveModulus == 1 then x else previous k (x-1)

private def advance (a : ℕ) : ℕ :=
  let q := previous 128 a
  let p := previous 128 (min (a+q) (2*a-1))
  let b := endpoint a p q
  if good a b p q then b+1 else a

private theorem advance_sound (a : ℕ) : Span a (advance a) := by
  simp only [advance]
  split
  next h => exact good_span h
  next => intro n hl hu; omega

private def walk : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => walk k (advance a)

private theorem walk_sound (k a : ℕ) : Span a (walk k a) := by
  induction k generalizing a with
  | zero => intro n h hn; simp [walk] at hn; omega
  | succ k ih => exact join (advance_sound a) (ih _)

private theorem certified (k : ℕ) {a b : ℕ}
    (h : b = walk k a) : Span a b := h ▸ walk_sound k a

private theorem part0 : Span 7001 97392 := by
  apply certified 1000
  decide +kernel

private theorem part1 : Span 97392 303579 := by
  apply certified 1000
  decide +kernel

private theorem part2 : Span 303579 628845 := by
  apply certified 1000
  decide +kernel

private theorem part3 : Span 628845 1075467 := by
  apply certified 1000
  decide +kernel

private theorem part4 : Span 1075467 1643931 := by
  apply certified 1000
  decide +kernel

private theorem part5 : Span 1643931 2334846 := by
  apply certified 1000
  decide +kernel

private theorem part6 : Span 2334846 3148811 := by
  apply certified 1000
  decide +kernel

private theorem part7 : Span 3148811 4086016 := by
  apply certified 1000
  decide +kernel

private theorem part8 : Span 4086016 5145616 := by
  apply certified 1000
  decide +kernel

private theorem part9 : Span 5145616 6034933 := by
  apply certified 761
  decide +kernel
theorem finite_corridor : ∀ n : ℕ, 7000 < n → n ≤ 6034457 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧
      max (p-n) (n/2+1) ≤ q ∧ q ≤ n := by
  have h : Span 7001 6034933 := (join (join (join (join part0 part1) (join part2 part3)) (join (join part4 part5) (join part6 part7))) (join part8 part9))
  intro n hn hu
  exact h n (by omega) (by omega)

private theorem prime4439997995759 : Nat.Prime 4439997995759 := by
  apply lucas_primality 4439997995759 ((7 : ℕ) : ZMod 4439997995759)
  · change (7 : ZMod 4439997995759)^4439997995758 = 1
    reduce_mod_char
  intro r hr hd
  have hf : 4439997995759-1 = 2*(13*(97*(661*(1627*(1637))))) := by decide
  rw [hf] at hd
  simp only [Nat.Prime.dvd_mul hr, (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 13)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 97)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 661)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 1627)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 1637))] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · change (7 : ZMod 4439997995759)^2219998997879 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 4439997995759)^341538307366 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 4439997995759)^45773175214 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 4439997995759)^6717092278 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 4439997995759)^2728947754 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 4439997995759)^2712277334 ≠ 1
    reduce_mod_char
    decide

private theorem prime2219998997917 : Nat.Prime 2219998997917 := by
  apply lucas_primality 2219998997917 ((6 : ℕ) : ZMod 2219998997917)
  · change (6 : ZMod 2219998997917)^2219998997916 = 1
    reduce_mod_char
  intro r hr hd
  have hf : 2219998997917-1 = 2*(2*(3*(3*(3*(3*(7*(17*(131*(419*(1049)))))))))) := by decide
  rw [hf] at hd
  simp only [Nat.Prime.dvd_mul hr, (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 7)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 17)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 131)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 419)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 1049))] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (6 : ZMod 2219998997917)^1109999498958 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^1109999498958 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^739999665972 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^739999665972 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^739999665972 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^739999665972 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^317142713988 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^130588176348 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^16946557236 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^5298326964 ≠ 1
    reduce_mod_char
    decide
  · change (6 : ZMod 2219998997917)^2116300284 ≠ 1
    reduce_mod_char
    decide

private theorem prime4439999478433 : Nat.Prime 4439999478433 := by
  apply lucas_primality 4439999478433 ((5 : ℕ) : ZMod 4439999478433)
  · change (5 : ZMod 4439999478433)^4439999478432 = 1
    reduce_mod_char
  intro r hr hd
  have hf : 4439999478433-1 = 2*(2*(2*(2*(2*(3*(7*(23*(43*(59*(199*(569))))))))))) := by decide
  rw [hf] at hd
  simp only [Nat.Prime.dvd_mul hr, (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 7)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 23)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 43)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 59)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 199)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 569))] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (5 : ZMod 4439999478433)^2219999739216 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^2219999739216 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^2219999739216 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^2219999739216 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^2219999739216 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^1479999826144 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^634285639776 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^193043455584 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^103255801824 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^75254228448 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^22311555168 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4439999478433)^7803162528 ≠ 1
    reduce_mod_char
    decide

private theorem prime2219999740661 : Nat.Prime 2219999740661 := by
  apply lucas_primality 2219999740661 ((3 : ℕ) : ZMod 2219999740661)
  · change (3 : ZMod 2219999740661)^2219999740660 = 1
    reduce_mod_char
  intro r hr hd
  have hf : 2219999740661-1 = 2*(2*(5*(13*(13*(31*(79*(269*(997)))))))) := by decide
  rw [hf] at hd
  simp only [Nat.Prime.dvd_mul hr, (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 13)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 31)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 79)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 269)), (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 997))] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (3 : ZMod 2219999740661)^1109999870330 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^1109999870330 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^443999948132 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^170769210820 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^170769210820 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^71612894860 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^28101262540 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^8252787140 ≠ 1
    reduce_mod_char
    decide
  · change (3 : ZMod 2219999740661)^2226679780 ≠ 1
    reduce_mod_char
    decide

private theorem upper0 : Span 2219999000001 2219999742863 := by
  apply interval (b := 2219999742862) prime4439997995759 prime2219998997917 <;> decide

private theorem upper1 : Span 2219999742863 2220000484200 := by
  apply interval (b := 2220000484199) prime4439999478433 prime2219999740661 <;> decide

/-- The top million integers of the original finite corridor. -/
theorem top_million : ∀ n : ℕ, 2219999000001 ≤ n → n ≤ 2220000000000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧
      max (p-n) (n/2+1) ≤ q ∧ q ≤ n := by
  intro n hn hu
  exact join upper0 upper1 n hn (by omega)

/-- The prime pair asserted in the proof of Lemma 3.2 of Balasubramanian and
Soundararajan (1996) implies the Finset formulation in the project. -/
theorem of_paper_interval {n p q : ℕ} (hn : 7000 < n)
    (hp : p.Prime) (hq : q.Prime)
    (lower : 2*(n:ℝ) - Real.sqrt n ≤ p)
    (upper : (p:ℝ) ≤ 2*n - Real.sqrt n / (1 + Real.sqrt 2))
    (hqn : p-n < q) (hle : q ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧
      ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).Nonempty := by
  have hN : (7000:ℝ) < n := by exact_mod_cast hn
  have root := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have small : 2 * Real.sqrt n < n := by
    by_contra! h
    have := mul_self_le_mul_self (show 0 ≤ (n:ℝ) by positivity) h
    nlinarith
  have hpos : 0 < Real.sqrt (n:ℝ) / (1 + Real.sqrt 2) := by positivity
  have pUpper : p < 2*n := by exact_mod_cast (show (p:ℝ) < 2*n by linarith)
  have half : 3*n < 2*p := by exact_mod_cast (show 3*(n:ℝ) < 2*p by linarith)
  have d : (↑(2*n-p) : ℝ) ≤ Real.sqrt n := by
    rw [Nat.cast_sub pUpper.le]; push_cast; linarith
  have hd := mul_self_le_mul_self (show 0 ≤ (↑(2*n-p) : ℝ) by positivity) d
  have hs : (2*n-p)^2 ≤ n := by
    exact_mod_cast (show (↑(2*n-p) : ℝ)^2 ≤ n by nlinarith only [hd, root])
  exact ⟨p,hp,by omega,pUpper,hs,q,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega),hle⟩,hq⟩⟩

#print axioms of_paper_interval

#print axioms finite_corridor
#print axioms top_million
end GrahamPrimeCorridor
