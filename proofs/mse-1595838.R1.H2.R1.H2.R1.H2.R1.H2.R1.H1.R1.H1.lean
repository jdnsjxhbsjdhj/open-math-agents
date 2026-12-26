import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Proof of mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1:
For every n in [9, 300] such that n + 1 is neither prime nor twice a prime,
we separate (Nat.fib n).totient from (Nat.fib (n + 1)).totient via rigorous
upper and lower interval bounds from trial division up to threshold B:
stripping all prime factors < B from m yields m = s * rem with gcd(s, rem) = 1,
s.totient * den = s * num, and every prime factor of rem at least B.
Thus m.totient * den <= m * num and (for rem < B ^ (k + 1))
m * num * (B - 1) ^ k <= m.totient * den * B ^ k.
Using B = 100 (165 cases), B = 500 (33 cases), B = 2000 (n = 170, 230), and
B = 5000 (n = 65) separates all 201 cases cleanly.
-/

namespace OMA.Mse1595838_TotientFib_Proof

open Finset

/- Fast linear Fibonacci for kernel evaluation. -/

private def fibFastLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibFastLoop k b (a + b)

private lemma fibFastLoop_eq (k : ℕ) :
    ∀ i a b, a = Nat.fib i → b = Nat.fib (i + 1) → fibFastLoop k a b = Nat.fib (i + k) := by
  induction k with
  | zero => intro i a b ha _; simpa [fibFastLoop] using ha
  | succ k ih =>
    intro i a b ha hb
    change fibFastLoop k b (a + b) = Nat.fib (i + (k + 1))
    rw [ih (i + 1) b (a + b) hb (by rw [ha, hb, Nat.fib_add_two, add_comm])]
    congr 1; omega

private def fibFast (n : ℕ) : ℕ := fibFastLoop n 0 1

private lemma fibFast_eq (n : ℕ) : fibFast n = Nat.fib n := by
  simpa [fibFast] using fibFastLoop_eq n 0 0 1 rfl rfl

/- Strip all powers of a divisor d >= 2 from a positive integer rem. -/

private def stripPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem, acc => (rem, acc)
  | fuel + 1, d, rem, acc =>
    if rem % d = 0 then stripPow fuel d (rem / d) (acc * d)
    else (rem, acc)

private lemma stripPow_spec (fuel d : ℕ) (hd : 2 ≤ d) :
    ∀ rem acc, 0 < rem → rem ≤ fuel →
      let res := stripPow fuel d rem acc
      res.1 * res.2 = rem * acc ∧ 0 < res.1 ∧ ¬ d ∣ res.1 ∧
      ∃ e : ℕ, res.2 = acc * d ^ e := by
  induction fuel with
  | zero =>
    intro rem acc hpos hle
    omega
  | succ fuel ih =>
    intro rem acc hpos hle
    unfold stripPow
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hdvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hpos' : 0 < rem / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
      have hlt' : rem / d < rem := Nat.div_lt_self hpos (by omega)
      have hspec := ih (rem / d) (acc * d) hpos' (by omega)
      rcases hspec with ⟨hmul, hrpos, hndvd, e, he⟩
      refine ⟨?_, hrpos, hndvd, e + 1, ?_⟩
      · calc (stripPow fuel d (rem / d) (acc * d)).1 * (stripPow fuel d (rem / d) (acc * d)).2
            = (rem / d) * (acc * d) := hmul
          _ = (d * (rem / d)) * acc := by ring
          _ = rem * acc := by rw [Nat.mul_div_cancel' hdvd]
      · rw [he]; ring
    · simp only [hdiv, ↓reduceIte]
      refine ⟨trivial, hpos, fun h => hdiv (Nat.mod_eq_zero_of_dvd h), 0, by simp⟩

/- Trial-division loop over d = 2, 3, ..., limit - 1. -/

private def trialLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, rem, num, den => (rem, num, den)
  | steps + 1, d, rem, num, den =>
    if rem % d = 0 then
      let res := stripPow rem d rem 1
      trialLoop steps (d + 1) res.1 (num * (d - 1)) (den * d)
    else
      trialLoop steps (d + 1) rem num den

private lemma trialLoop_spec (steps : ℕ) :
    ∀ d m rem num den, 2 ≤ d → 0 < rem → 0 < den → rem ∣ m →
      Nat.Coprime (m / rem) rem →
      (m / rem).totient * den = (m / rem) * num →
      (∀ q : ℕ, q.Prime → q < d → ¬ q ∣ rem) →
      let out := trialLoop steps d rem num den
      0 < out.1 ∧ 0 < out.2.2 ∧ out.1 ∣ m ∧
      Nat.Coprime (m / out.1) out.1 ∧
      (m / out.1).totient * out.2.2 = (m / out.1) * out.2.1 ∧
      (∀ q : ℕ, q.Prime → q < d + steps → ¬ q ∣ out.1) := by
  induction steps with
  | zero =>
    intro d m rem num den _ hpos hden hdvd hcop htot hrough
    exact ⟨hpos, hden, hdvd, hcop, htot, hrough⟩
  | succ steps ih =>
    intro d m rem num den hd hpos hden hdvd hcop htot hrough
    unfold trialLoop
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hddvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hd_prime : d.Prime := by
        have hmin_p := Nat.minFac_prime (by omega : d ≠ 1)
        have hmin_le := Nat.minFac_le (by omega : 0 < d)
        have hmin_dvd : d.minFac ∣ rem := (Nat.minFac_dvd d).trans hddvd
        have hge : d ≤ d.minFac := by
          by_contra hlt
          exact hrough d.minFac hmin_p (by omega) hmin_dvd
        have heq : d.minFac = d := le_antisymm hmin_le hge
        exact heq ▸ hmin_p
      have hsp := stripPow_spec rem d hd rem 1 hpos le_rfl
      rcases hsp with ⟨hmul, hpos', hndvd, e, he⟩
      rw [mul_one] at hmul
      rw [one_mul] at he
      set rem' := (stripPow rem d rem 1).1
      set pw := (stripPow rem d rem 1).2
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        rw [he, mul_one] at hmul
        rw [← hmul] at hddvd
        exact hndvd hddvd
      have hrem_eq : rem = rem' * d ^ e := by rw [← he, hmul]
      have hdvd' : rem' ∣ m := dvd_trans ⟨d ^ e, hrem_eq⟩ hdvd
      have hdiv_eq : m / rem' = (m / rem) * d ^ e := by
        apply Nat.eq_of_mul_eq_mul_right hpos'
        calc (m / rem') * rem' = m := Nat.div_mul_cancel hdvd'
          _ = (m / rem) * rem := (Nat.div_mul_cancel hdvd).symm
          _ = (m / rem) * (rem' * d ^ e) := by rw [hrem_eq]
          _ = (m / rem) * d ^ e * rem' := by ring
      have hcop_de_rem' : Nat.Coprime (d ^ e) rem' :=
        (hd_prime.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hcop_s_rem' : Nat.Coprime (m / rem) rem' :=
        hcop.coprime_dvd_right ⟨d ^ e, hrem_eq⟩
      have hcop_s_de : Nat.Coprime (m / rem) (d ^ e) :=
        hcop.coprime_dvd_right ⟨rem', by rw [hrem_eq, mul_comm]⟩
      have hcop' : Nat.Coprime (m / rem') rem' := by
        rw [hdiv_eq]
        exact hcop_s_rem'.mul_left hcop_de_rem'
      have htot_de : (d ^ e).totient * d = d ^ e * (d - 1) := by
        rw [Nat.totient_prime_pow hd_prime (by omega)]
        calc d ^ (e - 1) * (d - 1) * d = (d ^ (e - 1) * d) * (d - 1) := by ring
          _ = d ^ ((e - 1) + 1) * (d - 1) := by rw [pow_succ]
          _ = d ^ e * (d - 1) := by rw [Nat.sub_add_cancel he_pos]
      have htot' : (m / rem').totient * (den * d) = (m / rem') * (num * (d - 1)) := by
        rw [hdiv_eq, Nat.totient_mul hcop_s_de]
        calc (m / rem).totient * (d ^ e).totient * (den * d)
            = ((m / rem).totient * den) * ((d ^ e).totient * d) := by ring
          _ = ((m / rem) * num) * (d ^ e * (d - 1)) := by rw [htot, htot_de]
          _ = (m / rem) * d ^ e * (num * (d - 1)) := by ring
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem' := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hndvd hqdvd
        · exact hrough q hqp (by omega) (hqdvd.trans ⟨d ^ e, hrem_eq⟩)
      have hnext := ih (d + 1) m rem' (num * (d - 1)) (den * d) (by omega) hpos' (by positivity) hdvd' hcop' htot' hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext
    · simp only [hdiv, ↓reduceIte]
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hdiv (Nat.mod_eq_zero_of_dvd hqdvd)
        · exact hrough q hqp (by omega) hqdvd
      have hnext := ih (d + 1) m rem num den (by omega) hpos hden hdvd hcop htot hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext

/- Lower bound on totient for B-rough numbers with rem < B ^ (k + 1). -/

private lemma totient_ge_of_rough {rem B k : ℕ} (hB : 2 ≤ B) (hpos : 0 < rem)
    (hrough : ∀ q : ℕ, q.Prime → q < B → ¬ q ∣ rem) (hlt : rem < B ^ (k + 1)) :
    rem * (B - 1) ^ k ≤ rem.totient * B ^ k := by
  have hgeB : ∀ q ∈ rem.primeFactors, B ≤ q := by
    intro q hq
    by_contra hltq
    exact hrough q (Nat.prime_of_mem_primeFactors hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
  have hcard_le : rem.primeFactors.card ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ rem.primeFactors.card := by omega
    have hpow_le : B ^ (k + 1) ≤ ∏ q ∈ rem.primeFactors, q := by
      calc B ^ (k + 1) ≤ B ^ rem.primeFactors.card := Nat.pow_le_pow_right (by omega) hk1
        _ = ∏ _q ∈ rem.primeFactors, B := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ rem.primeFactors, q := Finset.prod_le_prod' (fun q hq => hgeB q hq)
    have hprod_le : ∏ q ∈ rem.primeFactors, q ≤ rem := by
      have hdvd : ∏ q ∈ rem.primeFactors, q ∣ rem := Nat.prod_primeFactors_dvd rem
      exact Nat.le_of_dvd hpos hdvd
    omega
  have htot_eq := Nat.totient_mul_prod_primeFactors rem
  -- htot_eq : rem.totient * ∏ p ∈ rem.primeFactors, p = rem * ∏ p ∈ rem.primeFactors, (p - 1)
  have hprod_pos : 0 < ∏ q ∈ rem.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  have hterm : (B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q ≤
      B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hqB : B ≤ q := hgeB q hq
    zify [show 1 ≤ B by omega, show 1 ≤ q by omega]
    nlinarith
  have htail : (B - 1) ^ (k - rem.primeFactors.card) ≤ B ^ (k - rem.primeFactors.card) :=
    Nat.pow_le_pow_left (by omega) _
  have hfull : (rem * (B - 1) ^ k) * ∏ q ∈ rem.primeFactors, q ≤
      (rem.totient * B ^ k) * ∏ q ∈ rem.primeFactors, q := by
    have hk_eq : k = rem.primeFactors.card + (k - rem.primeFactors.card) := (Nat.add_sub_of_le hcard_le).symm
    conv_lhs => rw [hk_eq, pow_add]
    conv_rhs => rw [hk_eq, pow_add]
    calc rem * ((B - 1) ^ rem.primeFactors.card * (B - 1) ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q
        = rem * ((B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q) *
            (B - 1) ^ (k - rem.primeFactors.card) := by ring
      _ ≤ rem * (B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1)) *
            B ^ (k - rem.primeFactors.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left rem hterm) htail
      _ = (rem * ∏ q ∈ rem.primeFactors, (q - 1)) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by ring
      _ = (rem.totient * ∏ q ∈ rem.primeFactors, q) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by rw [← htot_eq]
      _ = rem.totient * (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q := by ring
  exact Nat.le_of_mul_le_mul_right hfull hprod_pos

/- Count minimal k such that rem < B ^ (k + 1). -/

private def countPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, rem, B, pw =>
    if rem < pw then 0
    else 1 + countPowAux fuel rem B (pw * B)

private lemma countPowAux_spec (fuel rem B : ℕ) (hB : 2 ≤ B) :
    ∀ pw, 0 < pw → rem < pw * B ^ fuel →
      rem < pw * B ^ (countPowAux fuel rem B pw) := by
  induction fuel with
  | zero =>
    intro pw _ hlt
    simpa [countPowAux] using hlt
  | succ fuel ih =>
    intro pw hpw hlt
    unfold countPowAux
    by_cases h : rem < pw
    · simp only [h, ↓reduceIte, pow_zero, mul_one]
    · simp only [h, ↓reduceIte]
      have hpw' : 0 < pw * B := by positivity
      have hlt' : rem < (pw * B) * B ^ fuel := by
        calc rem < pw * B ^ (fuel + 1) := hlt
          _ = (pw * B) * B ^ fuel := by rw [pow_succ']; ring
      have hrec := ih (pw * B) hpw' hlt'
      calc rem < (pw * B) * B ^ countPowAux fuel rem B (pw * B) := hrec
        _ = pw * B ^ (1 + countPowAux fuel rem B (pw * B)) := by rw [add_comm, pow_succ']; ring

private def countPow (rem B : ℕ) : ℕ := countPowAux (Nat.log2 rem + 1) rem B B

private lemma countPow_spec (rem B : ℕ) (hB : 2 ≤ B) :
    rem < B ^ (countPow rem B + 1) := by
  have hlog : rem < 2 ^ (Nat.log2 rem + 1) := by
    by_cases h0 : rem = 0
    · subst h0; decide
    · exact Nat.lt_log2_self
  have hlt : rem < B * B ^ (Nat.log2 rem + 1) := by
    have h1 : 2 ^ (Nat.log2 rem + 1) ≤ B ^ (Nat.log2 rem + 1) := Nat.pow_le_pow_left hB _
    have h2 : B ^ (Nat.log2 rem + 1) ≤ B * B ^ (Nat.log2 rem + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h := countPowAux_spec (Nat.log2 rem + 1) rem B hB B (by omega) hlt
  calc rem < B * B ^ countPow rem B := h
    _ = B ^ (countPow rem B + 1) := by rw [pow_succ']

/- Combined interval bounds for m.totient from trial division up to B. -/

private def totBounds (m B : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (rem, num, den) := trialLoop (B - 2) 2 m 1 1
  let k := countPow rem B
  (m * num * (B - 1) ^ k, den * B ^ k, m * num, den)

private lemma totBounds_spec {m B : ℕ} (hm : 0 < m) (hB : 2 ≤ B) :
    let (ln, ld, un, ud) := totBounds m B
    ln ≤ m.totient * ld ∧ m.totient * ud ≤ un ∧ 0 < ld ∧ 0 < ud := by
  have htr := trialLoop_spec (B - 2) 2 m m 1 1 le_rfl hm one_pos dvd_rfl
    (by rw [Nat.div_self hm]; exact Nat.coprime_one_left m)
    (by rw [Nat.div_self hm]; simp)
    (fun q hqp hqlt => absurd hqlt (not_lt.mpr hqp.two_le))
  have hstep : 2 + (B - 2) = B := by omega
  rw [hstep] at htr
  rcases htr with ⟨hrem_pos, hden_pos, hrem_dvd, hcop, htot, hrough⟩
  set out := trialLoop (B - 2) 2 m 1 1
  set rem := out.1
  set num := out.2.1
  set den := out.2.2
  set k := countPow rem B
  have hm_eq : m = (m / rem) * rem := (Nat.div_mul_cancel hrem_dvd).symm
  have hmtot : m.totient = (m / rem).totient * rem.totient := by
    conv_lhs => rw [hm_eq]
    exact Nat.totient_mul hcop
  have hub : m.totient * den ≤ m * num := by
    rw [hmtot]
    calc (m / rem).totient * rem.totient * den
        = ((m / rem).totient * den) * rem.totient := by ring
      _ = ((m / rem) * num) * rem.totient := by rw [htot]
      _ ≤ ((m / rem) * num) * rem := Nat.mul_le_mul_left _ (Nat.totient_le rem)
      _ = ((m / rem) * rem) * num := by ring
      _ = m * num := by rw [← hm_eq]
  have hlb_rem := totient_ge_of_rough hB hrem_pos hrough (countPow_spec rem B hB)
  have hlb : m * num * (B - 1) ^ k ≤ m.totient * (den * B ^ k) := by
    rw [hmtot]
    calc m * num * (B - 1) ^ k
        = ((m / rem) * rem) * num * (B - 1) ^ k := by rw [← hm_eq]
      _ = ((m / rem) * num) * (rem * (B - 1) ^ k) := by ring
      _ ≤ ((m / rem) * num) * (rem.totient * B ^ k) := Nat.mul_le_mul_left _ hlb_rem
      _ = ((m / rem).totient * den) * (rem.totient * B ^ k) := by rw [← htot]
      _ = (m / rem).totient * rem.totient * (den * B ^ k) := by ring
  exact ⟨hlb, hub, Nat.mul_pos hden_pos (pow_pos (by omega) k), hden_pos⟩

private def separatedAt (n B : ℕ) : Bool :=
  let (l1n, l1d, u1n, u1d) := totBounds (fibFast n) B
  let (l2n, l2d, u2n, u2d) := totBounds (fibFast (n + 1)) B
  decide (u1n * l2d < l2n * u1d ∨ u2n * l1d < l1n * u2d)

private lemma totient_fib_ne_of_separatedAt {n B : ℕ} (hn : 1 ≤ n) (hB : 2 ≤ B)
    (hsep : separatedAt n B = true) :
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient := by
  intro heq
  have hf1 : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hf2 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have hb1 := totBounds_spec hf1 hB
  have hb2 := totBounds_spec hf2 hB
  unfold separatedAt at hsep
  rw [fibFast_eq, fibFast_eq, decide_eq_true_eq] at hsep
  rcases h1eq : totBounds (Nat.fib n) B with ⟨l1n, l1d, u1n, u1d⟩
  rcases h2eq : totBounds (Nat.fib (n + 1)) B with ⟨l2n, l2d, u2n, u2d⟩
  rw [h1eq] at hb1 hsep
  rw [h2eq] at hb2 hsep
  dsimp only at hb1 hb2 hsep
  rcases hb1 with ⟨hl1, hu1, _, _⟩
  rcases hb2 with ⟨hl2, hu2, _, _⟩
  rcases hsep with hlt | hlt
  · have h1 : (Nat.fib n).totient * (u1d * l2d) ≤ u1n * l2d := by
      calc (Nat.fib n).totient * (u1d * l2d) = ((Nat.fib n).totient * u1d) * l2d := by ring
        _ ≤ u1n * l2d := Nat.mul_le_mul_right l2d hu1
    have h2 : l2n * u1d ≤ (Nat.fib n).totient * (u1d * l2d) := by
      calc l2n * u1d ≤ ((Nat.fib (n + 1)).totient * l2d) * u1d := Nat.mul_le_mul_right u1d hl2
        _ = (Nat.fib n).totient * (u1d * l2d) := by rw [← heq]; ring
    exact absurd (h2.trans h1) (not_le_of_gt hlt)
  · have h1 : (Nat.fib (n + 1)).totient * (u2d * l1d) ≤ u2n * l1d := by
      calc (Nat.fib (n + 1)).totient * (u2d * l1d) = ((Nat.fib (n + 1)).totient * u2d) * l1d := by ring
        _ ≤ u2n * l1d := Nat.mul_le_mul_right l1d hu2
    have h2 : l1n * u2d ≤ (Nat.fib (n + 1)).totient * (u2d * l1d) := by
      calc l1n * u2d ≤ ((Nat.fib n).totient * l1d) * u2d := Nat.mul_le_mul_right u2d hl1
        _ = (Nat.fib (n + 1)).totient * (u2d * l1d) := by rw [heq]; ring
    exact absurd (h2.trans h1) (not_le_of_gt hlt)

private def isSmallPrime (m : ℕ) : Bool :=
  decide (m.Prime)

private def isQualifying (n : ℕ) : Bool :=
  !(isSmallPrime (n + 1)) && !((n + 1) % 2 == 0 && isSmallPrime ((n + 1) / 2))

private def separatedAdaptive (n : ℕ) : Bool :=
  if separatedAt n 100 then true
  else if separatedAt n 500 then true
  else if separatedAt n 2000 then true
  else separatedAt n 5000

private lemma all_separated :
    ∀ n ∈ Finset.Icc 9 300, isQualifying n = true → separatedAdaptive n = true := by
  decide +kernel

end OMA.Mse1595838_TotientFib_Proof

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p hn h8 hnotp hnot2r _ _ _ _ _ _ _ _ _ _ _
  have hmem : n ∈ Finset.Icc 9 300 := Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hq : OMA.Mse1595838_TotientFib_Proof.isQualifying n = true := by
    unfold OMA.Mse1595838_TotientFib_Proof.isQualifying
      OMA.Mse1595838_TotientFib_Proof.isSmallPrime
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨hnotp, ?_⟩
    by_cases heven : (n + 1) % 2 = 0
    · right
      intro hp2
      exact hnot2r ((n + 1) / 2) hp2 (by omega)
    · left; exact heven
  have hsep := OMA.Mse1595838_TotientFib_Proof.all_separated n hmem hq
  unfold OMA.Mse1595838_TotientFib_Proof.separatedAdaptive at hsep
  split_ifs at hsep with h1 h2 h3
  · exact OMA.Mse1595838_TotientFib_Proof.totient_fib_ne_of_separatedAt (by omega) (by decide) h1
  · exact OMA.Mse1595838_TotientFib_Proof.totient_fib_ne_of_separatedAt (by omega) (by decide) h2
  · exact OMA.Mse1595838_TotientFib_Proof.totient_fib_ne_of_separatedAt (by omega) (by decide) h3
  · exact OMA.Mse1595838_TotientFib_Proof.totient_fib_ne_of_separatedAt (by omega) (by decide) hsep
