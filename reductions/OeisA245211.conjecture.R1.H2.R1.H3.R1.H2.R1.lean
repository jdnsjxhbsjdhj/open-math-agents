import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-! Remove from step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2 (mixed cofactors with at least three distinct primes, outside the two earlier families,) every cofactor `m` with every prime above `4K`,
`4 (K+2) F + m ≤ (K^2+K) m` and `m > 2K(K+1) gcd(m, F)`, where `F = ∑_{d ∣ m} d τ(d)` and `K = 4 τ(m) + 1` (`family3`): for
those no `p, q > 2 τ(m)` at all (prime or not) solve the fixed-point equation. The size condition says
`F/m ≤ τ + 1/(4(K+2))`, which holds once every prime of `m` is large compared with `ω K^2`.
What stays open: some prime of `m` at most `4K` (`H1`), and the rest outside the family (`H2`).

Idea: with `P = 2p+1`, `Q = 2q+1`, `D = K m - 4F`, `X = D P - K m`, `Y = D Q - K m` the equation is `X Y = 4 K m F`.
The size condition gives `D ≥ m/2` and, from `p ≥ 2τ + 1`, `X, Y ≥ m`. The smaller side has `P ≤ 4K`, below every
prime of `m`, so `m / gcd(m, F)` divides `Q`; then `X Y ≥ m · (m / g)(D - K g)` contradicts `X Y ≤ (K m)^2`.
Also removed from both remainders (`family6`, one large simple prime): `m = s t` with `t` prime, `t ∤ s`,
`t ∤ F(s)` and `t (K s - 8 F(s)) ≥ 2 K s (K s + 4 F(s)) + 4 F(s)`. There `D = t (K s - 8 F(s)) - 4 F(s)`, so `t`
divides `P` or `Q`; with `Q = t w` the equation gives `(D P - K m) w = K s (P - 1)` and `D P - K m = t u - 4 F(s) P`
with `u ≥ 1`, so `t < (K s + 4 F(s)) P`, while `P ≤ 2 K m / D` forces `D < 2 K s (K s + 4 F(s))`. -/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1

/-- One half of the integer core: the smaller cofactor is `X`; `m = g m₁` with `m₁ ∣ Q`. -/
lemma core4_half (m m1 g F K D P Q : ℤ) (hK5 : 5 ≤ K) (hm : 0 < m) (hmg : m = g * m1) (hg : 1 ≤ g)
    (hm2 : 2 * K * (K + 1) * g < m) (hD2 : m ≤ 2 * D) (hF4 : 4 * F ≤ K * m) (hX : m ≤ D * P - K * m)
    (hXY : D * P - K * m ≤ D * Q - K * m) (hprod : (D * P - K * m) * (D * Q - K * m) = K * m * (4 * F))
    (hsP : P ≤ 4 * K → m1 ≤ Q) : False := by
  have hDpos : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hKm : 0 < K * m := mul_pos hK0 hm
  have hm1 : 0 < m1 := by
    rcases lt_or_ge 0 m1 with h | h
    · exact h
    · exfalso
      have : g * m1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      linarith
  have hXpos : 0 < D * P - K * m := by linarith
  have hup : K * m * (4 * F) ≤ (K * m) * (K * m) := mul_le_mul_of_nonneg_left hF4 hKm.le
  have hXK : D * P - K * m ≤ K * m := by
    by_contra hc; push_neg at hc
    have h1 : (D * P - K * m) * (D * P - K * m) ≤ (D * P - K * m) * (D * Q - K * m) :=
      mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 := mul_self_lt_mul_self hKm.le hc
    linarith
  have hP : P ≤ 4 * K := by
    have h1 : D * P ≤ 2 * (K * m) := by linarith
    have hPpos : 0 < P := by
      by_contra hc; push_neg at hc
      have : D * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDpos.le hc
      linarith
    have h2 : m * P ≤ 2 * D * P := mul_le_mul_of_nonneg_right hD2 hPpos.le
    have h3 : m * P ≤ m * (4 * K) := by
      have e : m * (4 * K) = 4 * (K * m) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hm
  have hmQ := hsP hP
  have hKg : K * g ≤ D := by
    have h1 : K * g ≤ K * (K + 1) * g := by
      have e : K * (K + 1) * g = (K * g) * (K + 1) := by ring
      rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ K + 1 by linarith)
        (show (0 : ℤ) ≤ K * g by nlinarith)
      linarith
    have h2 : 2 * K * (K + 1) * g = 2 * (K * (K + 1) * g) := by ring
    linarith
  have hY : m1 * (D - K * g) ≤ D * Q - K * m := by
    have := mul_le_mul_of_nonneg_left hmQ hDpos.le
    have e : m1 * (D - K * g) = D * m1 - K * m := by rw [hmg]; ring
    linarith
  have hlow : m * (m1 * (D - K * g)) ≤ (D * P - K * m) * (D * Q - K * m) :=
    mul_le_mul hX hY (mul_nonneg hm1.le (by linarith)) hXpos.le
  have hfin : (m * m1) * (D - K * g) ≤ (m * m1) * (K * K * g) := by
    have e1 : m * (m1 * (D - K * g)) = (m * m1) * (D - K * g) := by ring
    have e2 : (K * m) * (K * m) = (m * m1) * (K * K * g) := by rw [hmg]; ring
    linarith
  have h5 := le_of_mul_le_mul_left hfin (mul_pos hm hm1)
  have h6 : 2 * D ≤ 2 * K * (K + 1) * g := by nlinarith
  linarith

/-- Integer core of the third family. -/
lemma core4 (m m1 g F K t D P Q : ℤ) (ht : 1 ≤ t) (hK : K = 4 * t + 1) (hm : 0 < m) (hmg : m = g * m1)
    (hg : 1 ≤ g) (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m) (hm2 : 2 * K * (K + 1) * g < m)
    (hD : D = K * m - 4 * F) (heq : 4 * F * P * Q = K * m * (P - 1) * (Q - 1)) (hP : K + 2 ≤ P)
    (hQ : K + 2 ≤ Q) (hsP : P ≤ 4 * K → m1 ≤ Q) (hsQ : Q ≤ 4 * K → m1 ≤ P) : False := by
  have hK5 : 5 ≤ K := by linarith
  have hDm : (K + 1) * m ≤ (K + 2) * D := by
    have e : (K + 2) * D - (K + 1) * m = (K * K + K) * m - (4 * (K + 2) * F + m) := by rw [hD]; ring
    linarith
  have hD2 : m ≤ 2 * D := by
    have h1 : (K + 2) * m ≤ (K + 2) * (2 * D) := by
      have : (K + 2) * m ≤ 2 * ((K + 1) * m) := by nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hDpos : 0 < D := by linarith
  have hF4 : 4 * F ≤ K * m := by
    have h1 : (K + 2) * (4 * F) ≤ (K + 2) * (K * m) := by
      have e : (K + 2) * (K * m) = (K * K + K) * m + K * m := by ring
      have : 0 ≤ K * m := by nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hid : D * P * Q = K * m * (P + Q - 1) := by rw [hD]; linear_combination (-1 : ℤ) * heq
  have hprod : (D * P - K * m) * (D * Q - K * m) = K * m * (4 * F) := by
    linear_combination D * hid - (K * m) * hD
  have hX : m ≤ D * P - K * m := by
    have h1 : D * (K + 2) ≤ D * P := mul_le_mul_of_nonneg_left hP hDpos.le
    have e : D * (K + 2) - K * m - m = (K + 2) * D - (K + 1) * m := by ring
    linarith
  have hY : m ≤ D * Q - K * m := by
    have h1 : D * (K + 2) ≤ D * Q := mul_le_mul_of_nonneg_left hQ hDpos.le
    have e : D * (K + 2) - K * m - m = (K + 2) * D - (K + 1) * m := by ring
    linarith
  rcases le_total (D * P - K * m) (D * Q - K * m) with hle | hle
  · exact core4_half m m1 g F K D P Q hK5 hm hmg hg hm2 hD2 hF4 hX hle hprod hsP
  · exact core4_half m m1 g F K D Q P hK5 hm hmg hg hm2 hD2 hF4 hY hle (by rw [← hprod]; ring) hsQ

/-- Third family, for any cofactor `m` and any value `F` that the equation uses: every prime of `m` above `4K`,
`4 (K+2) F + m ≤ (K^2+K) m` and `m > 2K(K+1) gcd(m, F)` (with `K = 4t+1`) leave no `p, q > 2t`. -/
theorem family3 (m F K t p q : ℕ) (hK : K = 4 * t + 1) (ht : 1 ≤ t) (hm : 0 < m)
    (hpr : ∀ r ∈ m.primeFactors, 4 * K < r) (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m)
    (hm2 : 2 * K * (K + 1) * Nat.gcd m F < m) (hp : 2 * t < p) (hq : 2 * t < q) :
    F * (2 * p + 1) * (2 * q + 1) ≠ K * m * p * q := by
  intro h
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd m F := ⟨_, rfl⟩
  rw [← hg] at hm2
  have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨m1, hm1⟩ : ∃ m1, m = g * m1 := by rw [hg]; exact Nat.gcd_dvd_left m F
  obtain ⟨F1, hF1⟩ : ∃ F1, F = g * F1 := by rw [hg]; exact Nat.gcd_dvd_right m F
  have hcop1 : m1.Coprime F1 := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := F) (by rw [← hg]; exact hg0)
    rw [← hg] at this
    have e1 : m / g = m1 := by rw [hm1]; exact Nat.mul_div_cancel_left m1 hg0
    have e2 : F / g = F1 := by rw [hF1]; exact Nat.mul_div_cancel_left F1 hg0
    rwa [e1, e2] at this
  have hmFQ : ∀ a b : ℕ, m ∣ F * ((2 * a + 1) * (2 * b + 1)) → 2 * a + 1 ≤ 4 * K → m1 ≤ 2 * b + 1 := by
    intro a b hdvd hab
    have hc : m.Coprime (2 * a + 1) := by
      by_contra hc
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc
      have hrm : r ∣ m := dvd_trans hrd (Nat.gcd_dvd_left _ _)
      have hra : r ∣ 2 * a + 1 := dvd_trans hrd (Nat.gcd_dvd_right _ _)
      have hmem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm.ne'⟩
      have h1 := hpr r hmem
      have h2 := Nat.le_of_dvd (by omega) hra
      omega
    have h1 : m ∣ (2 * a + 1) * (F * (2 * b + 1)) := by
      have e : (2 * a + 1) * (F * (2 * b + 1)) = F * ((2 * a + 1) * (2 * b + 1)) := by ring
      rw [e]; exact hdvd
    have h2 : m ∣ F * (2 * b + 1) := hc.dvd_of_dvd_mul_left h1
    rw [hm1, hF1, Nat.mul_assoc] at h2
    have h3 : m1 ∣ F1 * (2 * b + 1) := Nat.dvd_of_mul_dvd_mul_left hg0 h2
    exact Nat.le_of_dvd (by omega) (hcop1.dvd_of_dvd_mul_left h3)
  have hdvdP : m ∣ F * ((2 * p + 1) * (2 * q + 1)) := by
    have e : F * ((2 * p + 1) * (2 * q + 1)) = m * (K * p * q) := by
      calc F * ((2 * p + 1) * (2 * q + 1)) = F * (2 * p + 1) * (2 * q + 1) := by ring
        _ = K * m * p * q := h
        _ = m * (K * p * q) := by ring
    rw [e]; exact dvd_mul_right _ _
  have hdvdQ : m ∣ F * ((2 * q + 1) * (2 * p + 1)) := by rw [Nat.mul_comm (2 * q + 1)]; exact hdvdP
  have heqZ : 4 * (F : ℤ) * (2 * p + 1) * (2 * q + 1) =
      (K : ℤ) * m * ((2 * p + 1) - 1) * ((2 * q + 1) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at this
    linear_combination 4 * this
  have hsPZ : (2 * (p : ℤ) + 1) ≤ 4 * K → (m1 : ℤ) ≤ 2 * q + 1 := fun h' => by
    have := hmFQ p q hdvdP (by exact_mod_cast h'); exact_mod_cast this
  have hsQZ : (2 * (q : ℤ) + 1) ≤ 4 * K → (m1 : ℤ) ≤ 2 * p + 1 := fun h' => by
    have := hmFQ q p hdvdQ (by exact_mod_cast h'); exact_mod_cast this
  have hKZ : (K : ℤ) = 4 * t + 1 := by exact_mod_cast hK
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hmgZ : (m : ℤ) = g * m1 := by exact_mod_cast hm1
  have hgZ : (1 : ℤ) ≤ g := by exact_mod_cast hg0
  have hFcZ : 4 * ((K : ℤ) + 2) * F + m ≤ ((K : ℤ) * K + K) * m := by exact_mod_cast hFc
  have hm2Z : 2 * (K : ℤ) * (K + 1) * g < m := by exact_mod_cast hm2
  have hPZ : (K : ℤ) + 2 ≤ 2 * p + 1 := by
    have : (2 * t : ℤ) < p := by exact_mod_cast hp
    linarith
  have hQZ : (K : ℤ) + 2 ≤ 2 * q + 1 := by
    have : (2 * t : ℤ) < q := by exact_mod_cast hq
    linarith
  exact core4 m m1 g F K t _ _ _ htZ hKZ hmZ hmgZ hgZ hFcZ hm2Z rfl heqZ hPZ hQZ hsPZ hsQZ

theorem divisorSum_mul6 {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
      (∑ d ∈ m.divisors, d * d.divisors.card) * (∑ d ∈ n.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

/-- `F(s t) = F(s) (2t+1)` for a prime `t ∤ s`. -/
theorem dsum_mul_prime (s t : ℕ) (ht : t.Prime) (hts : ¬ t ∣ s) :
    (∑ d ∈ (s * t).divisors, d * d.divisors.card) = (∑ d ∈ s.divisors, d * d.divisors.card) * (2 * t + 1) := by
  have hc : s.Coprime t := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd ht).mpr hts)
  have hsum : (∑ d ∈ t.divisors, d * d.divisors.card) = 2 * t + 1 := by
    simp [ht.divisors, Ne.symm ht.ne_one, mul_comm, add_comm]
  rw [divisorSum_mul6 hc, hsum]

/-- The case `t ∣ Q` of family 6, over `ℤ`. -/
lemma family6_half (s Fs K t P Q w : ℤ) (hs : 0 < s) (hFs : 0 ≤ Fs) (hK : 0 < K) (ht : 0 < t)
    (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hQw : Q = t * w)
    (E : (t * (K * s - 8 * Fs) - 4 * Fs) * P * Q = K * s * t * (P + Q - 1))
    (hb : 8 * t * Fs + (2 * K * s * (K * s + 4 * Fs) + 4 * Fs) ≤ t * (K * s)) : False := by
  have hKs : 0 < K * s := mul_pos hK hs
  set D := t * (K * s - 8 * Fs) - 4 * Fs with hDdef
  have hD : 2 * K * s * (K * s + 4 * Fs) ≤ D := by rw [hDdef]; nlinarith
  have hDpos : 0 < D := by nlinarith
  have hw : 0 < w := by
    rcases lt_or_ge 0 w with h | h
    · exact h
    · nlinarith
  have hXw : (D * P - K * s * t) * w = K * s * (P - 1) := by
    have h1 : t * ((D * P - K * s * t) * w - K * s * (P - 1)) = 0 := by
      rw [hQw] at E; linear_combination E
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ht.ne'
    · linarith
  have hX : 0 < D * P - K * s * t := by
    have : 0 < (D * P - K * s * t) * w := by rw [hXw]; nlinarith
    exact pos_of_mul_pos_left this hw.le
  have hXu : D * P - K * s * t = t * ((K * s - 8 * Fs) * P - K * s) - 4 * Fs * P := by
    rw [hDdef]; ring
  have hu : 1 ≤ (K * s - 8 * Fs) * P - K * s := by
    by_contra hcon
    push Not at hcon
    have : t * ((K * s - 8 * Fs) * P - K * s) ≤ 0 := by nlinarith
    nlinarith
  have htle : t ≤ K * s * (P - 1) + 4 * Fs * P := by
    have h1 : t ≤ t * ((K * s - 8 * Fs) * P - K * s) := by nlinarith
    have h2 : D * P - K * s * t ≤ (D * P - K * s * t) * w := by nlinarith
    nlinarith
  rcases le_or_gt P Q with hPQ | hPQ
  · -- `D P < 2 K s t`
    have hDP : D * P < 2 * K * s * t := by
      have : D * P * Q < 2 * K * s * t * Q := by nlinarith
      exact lt_of_mul_lt_mul_right this (by linarith)
    have h3 : t * D < (K * s + 4 * Fs) * (2 * K * s * t) := by
      have h4 : t * D ≤ (K * s * (P - 1) + 4 * Fs * P) * D := by nlinarith
      have h5 : (K * s * (P - 1) + 4 * Fs * P) * D < (K * s + 4 * Fs) * (D * P) := by nlinarith
      have h6 : (K * s + 4 * Fs) * (D * P) ≤ (K * s + 4 * Fs) * (2 * K * s * t) := by nlinarith
      linarith
    have : D < (K * s + 4 * Fs) * (2 * K * s) := by
      have h7 : t * D < t * ((K * s + 4 * Fs) * (2 * K * s)) := by linarith
      exact lt_of_mul_lt_mul_left h7 ht.le
    nlinarith
  · -- `D Q < 2 K s t` and `Q ≥ t`
    have hDQ : D * Q < 2 * K * s * t := by
      have : D * P * Q < 2 * K * s * t * P := by nlinarith
      have : D * Q * P < 2 * K * s * t * P := by linarith
      exact lt_of_mul_lt_mul_right this (by linarith)
    have hQt : t ≤ Q := by rw [hQw]; nlinarith
    have : t * D < t * (2 * K * s) := by nlinarith
    have : D < 2 * K * s := lt_of_mul_lt_mul_left this ht.le
    nlinarith

theorem family6 (s t Fs K p q : ℕ) (ht : t.Prime) (hFs : ¬ t ∣ Fs) (hs : 0 < s) (hK : 1 ≤ K)
    (hb : 8 * t * Fs + (2 * K * s * (K * s + 4 * Fs) + 4 * Fs) ≤ t * (K * s))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Fs * (2 * t + 1) * (2 * p + 1) * (2 * q + 1) ≠ K * (s * t) * p * q := by
  intro h
  have hdiv : t ∣ (2 * p + 1) ∨ t ∣ (2 * q + 1) := by
    have h1 : t ∣ Fs * (2 * t + 1) * (2 * p + 1) * (2 * q + 1) := by
      rw [h]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_mul_left t s) K) p) q
    rcases (Nat.Prime.dvd_mul ht).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul ht).mp h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul ht).mp h3 with h4 | h4
        · exact absurd h4 hFs
        · exfalso
          have : t ∣ 1 := (Nat.dvd_add_right (Dvd.intro 2 (by ring))).mp h4
          exact ht.one_lt.ne' (Nat.dvd_one.mp this)
      · exact Or.inl h3
    · exact Or.inr h2
  have hZ : ((Fs : ℤ) * (2 * t + 1) * (2 * p + 1) * (2 * q + 1)) = K * (s * t) * p * q := by
    exact_mod_cast h
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht.pos
  have hbZ : 8 * (t : ℤ) * Fs + (2 * K * s * (K * s + 4 * Fs) + 4 * Fs) ≤ t * (K * s) := by
    exact_mod_cast hb
  have E : ((t : ℤ) * (K * s - 8 * Fs) - 4 * Fs) * (2 * p + 1) * (2 * q + 1) =
      K * s * t * ((2 * p + 1) + (2 * q + 1) - 1) := by linear_combination (-4) * hZ
  rcases hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hwZ : ((2 * p + 1 : ℕ) : ℤ) = t * w := by exact_mod_cast hw
    push_cast at hwZ
    exact family6_half s Fs K t (2 * q + 1) (2 * p + 1) w (by exact_mod_cast hs) (by positivity)
      (by exact_mod_cast hK) ht0 (by omega) (by omega) hwZ (by linear_combination E) hbZ
  · have hwZ : ((2 * q + 1 : ℕ) : ℤ) = t * w := by exact_mod_cast hw
    push_cast at hwZ
    exact family6_half s Fs K t (2 * p + 1) (2 * q + 1) w (by exact_mod_cast hs) (by positivity)
      (by exact_mod_cast hK) ht0 (by omega) (by omega) hwZ E hbZ

/-- Family 6 in the form used by the remainder: `m = s t` with `t` a simple prime, `t ∤ F(s)`, `t` large. -/
theorem no_family6 (m s t p q : ℕ) (hm0 : 0 < m) (ht : t.Prime) (hts : ¬ t ∣ s) (hmst : m = s * t)
    (hFs : ¬ t ∣ ∑ d ∈ s.divisors, d * d.divisors.card)
    (hb : 8 * t * (∑ d ∈ s.divisors, d * d.divisors.card) +
      (2 * (4 * m.divisors.card + 1) * s * ((4 * m.divisors.card + 1) * s +
        4 * ∑ d ∈ s.divisors, d * d.divisors.card) + 4 * ∑ d ∈ s.divisors, d * d.divisors.card) ≤
      t * ((4 * m.divisors.card + 1) * s))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hmst; omega
    · exact h
  rw [hmst, dsum_mul_prime s t ht hts]
  rw [hmst] at hb
  exact family6 s t _ _ p q ht hFs hs (by omega) hb hp hq

/-- Mixed cofactors with at least three distinct primes, outside the two earlier families, with some prime of `m` at most `4K` (`K = 4 τ + 1`) give no fixed point. -/
def H1 : Prop := ∀ m p q : ℕ, ¬ Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card → m = r ^ e * s →
    16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1)) →
  ¬ (∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ ∑ d ∈ s.divisors, d * d.divisors.card →
    t * ((4 * m.divisors.card + 1) * s) < 8 * t * (∑ d ∈ s.divisors, d * d.divisors.card) +
      (2 * (4 * m.divisors.card + 1) * s * ((4 * m.divisors.card + 1) * s +
        4 * ∑ d ∈ s.divisors, d * d.divisors.card) + 4 * ∑ d ∈ s.divisors, d * d.divisors.card)) →
  (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * m.divisors.card + 1) * m * p * q

/-- Mixed cofactors with at least three distinct primes, outside the two earlier families, with every prime of `m` above `4K`, and `F/m` above `τ + 1/(4(K+2))` or `m ≤ 2K(K+1) gcd(m, F)` (`K = 4 τ + 1`, `F = ∑_{d ∣ m} d τ(d)`), give no fixed point. -/
def H2 : Prop := ∀ m p q : ℕ, ¬ Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card → m = r ^ e * s →
    16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1)) →
  (∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r) →
  ¬ (4 * ((4 * m.divisors.card + 1) + 2) * (∑ d ∈ m.divisors, d * d.divisors.card) + m ≤ ((4 * m.divisors.card + 1) * (4 * m.divisors.card + 1) + (4 * m.divisors.card + 1)) * m ∧
    2 * (4 * m.divisors.card + 1) * ((4 * m.divisors.card + 1) + 1) * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) < m) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ ∑ d ∈ s.divisors, d * d.divisors.card →
    t * ((4 * m.divisors.card + 1) * s) < 8 * t * (∑ d ∈ s.divisors, d * d.divisors.card) +
      (2 * (4 * m.divisors.card + 1) * s * ((4 * m.divisors.card + 1) * s +
        4 * ∑ d ∈ s.divisors, d * d.divisors.card) + 4 * ∑ d ∈ s.divisors, d * d.divisors.card)) →
  (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * m.divisors.card + 1) * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hf1 hf2
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  by_cases h6 : (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ ∑ d ∈ s.divisors, d * d.divisors.card →
      t * ((4 * m.divisors.card + 1) * s) < 8 * t * (∑ d ∈ s.divisors, d * d.divisors.card) +
        (2 * (4 * m.divisors.card + 1) * s * ((4 * m.divisors.card + 1) * s +
          4 * ∑ d ∈ s.divisors, d * d.divisors.card) + 4 * ∑ d ∈ s.divisors, d * d.divisors.card))
  swap
  · push Not at h6
    obtain ⟨s, t, ht, hts, hmst, hFs, hb⟩ := h6
    exact no_family6 m s t p q hm0 ht hts hmst hFs hb hp.one_lt.le hq.one_lt.le
  by_cases hpr : (∀ r ∈ m.primeFactors, 4 * (4 * m.divisors.card + 1) < r)
  · by_cases hfam : (4 * ((4 * m.divisors.card + 1) + 2) * (∑ d ∈ m.divisors, d * d.divisors.card) + m ≤ ((4 * m.divisors.card + 1) * (4 * m.divisors.card + 1) + (4 * m.divisors.card + 1)) * m ∧
    2 * (4 * m.divisors.card + 1) * ((4 * m.divisors.card + 1) + 1) * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) < m)
    · exact family3 m _ _ m.divisors.card p q rfl (Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm0.ne'⟩⟩)) hm0 hpr hfam.1 hfam.2 hpgt hqgt
    · exact h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hf1 hf2 hpr hfam h6
  · exact h1 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hf1 hf2 hpr h6

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1
