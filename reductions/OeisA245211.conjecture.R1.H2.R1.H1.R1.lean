import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1
import Mathlib.Tactic

/-! Remove from step OeisA245211.conjecture.R1.H2.R1.H1 (squarefree cofactors `m` with at least three primes) every
`m` with `gcd(m, F) = 1`, every prime of `m` above `4K`, `4 (K+2) F + m ≤ (K^2+K) m` and `m > 2K(K+1)`, where
`F = ∏_{r ∣ m} (2r+1)` and `K = 4·2^ω(m) + 1` (`family3`): for those no `p`, `q > 2·2^ω(m)` at all solve the equation.
The size condition says `F/m ≤ 2^ω + 1/(4(K+2))`, which holds once every prime of `m` exceeds about `ω K^2 / 2`.
What stays open: `gcd(m, F) > 1` (`H1`) and the coprime cofactors outside the family (`H2`).

Idea: with `P = 2p+1`, `Q = 2q+1`, `D = K m - 4F`, `X = D P - K m`, `Y = D Q - K m` the equation is
`X Y = 4 K m F`. The size condition gives `D ≥ m/2` and, from `p ≥ 2·2^ω + 1`, `X, Y ≥ m`. The smaller side has
`P ≤ 4K`, below every prime of `m`, so `m ∣ Q` (as `gcd(m, F) = 1`); then `X Y ≥ m · m (D - K)` contradicts
`X Y ≤ (K m)^2`. -/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1

/-- One half of the integer core: the smaller cofactor is `X`. -/
lemma core3_half (m F K D P Q : ℤ) (hK5 : 5 ≤ K) (hm : 0 < m) (hm2 : 2 * K * (K + 1) < m)
    (hD2 : m ≤ 2 * D) (hF4 : 4 * F ≤ K * m) (hX : m ≤ D * P - K * m)
    (hXY : D * P - K * m ≤ D * Q - K * m) (hprod : (D * P - K * m) * (D * Q - K * m) = K * m * (4 * F))
    (hsP : P ≤ 4 * K → m ≤ Q) : False := by
  have hDpos : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hKm : 0 < K * m := mul_pos hK0 hm
  have hXpos : 0 < D * P - K * m := by linarith
  have hup : K * m * (4 * F) ≤ (K * m) * (K * m) := mul_le_mul_of_nonneg_left hF4 hKm.le
  -- X ≤ K m
  have hXK : D * P - K * m ≤ K * m := by
    by_contra hc; push_neg at hc
    have h1 : (D * P - K * m) * (D * P - K * m) ≤ (D * P - K * m) * (D * Q - K * m) :=
      mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 := mul_self_lt_mul_self hKm.le hc
    linarith
  -- P ≤ 4 K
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
  -- Y ≥ m (D - K)
  have hDK : K * (K + 1) < D := by linarith
  have hDK' : K ≤ D := by nlinarith
  have hY : m * (D - K) ≤ D * Q - K * m := by
    have := mul_le_mul_of_nonneg_left hmQ hDpos.le
    have e : m * (D - K) = D * m - K * m := by ring
    linarith
  have hlow : m * (m * (D - K)) ≤ (D * P - K * m) * (D * Q - K * m) :=
    mul_le_mul hX hY (mul_nonneg hm.le (by linarith)) hXpos.le
  have hfin : (m * m) * (D - K) ≤ (m * m) * (K * K) := by
    have e1 : m * (m * (D - K)) = (m * m) * (D - K) := by ring
    have e2 : (K * m) * (K * m) = (m * m) * (K * K) := by ring
    linarith
  have := le_of_mul_le_mul_left hfin (mul_pos hm hm)
  nlinarith

/-- Integer core of the third family. -/
lemma core3 (m F K t D P Q : ℤ) (ht : 1 ≤ t) (hK : K = 4 * t + 1) (hm : 0 < m)
    (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m) (hm2 : 2 * K * (K + 1) < m) (hD : D = K * m - 4 * F)
    (heq : 4 * F * P * Q = K * m * (P - 1) * (Q - 1)) (hP : K + 2 ≤ P) (hQ : K + 2 ≤ Q)
    (hsP : P ≤ 4 * K → m ≤ Q) (hsQ : Q ≤ 4 * K → m ≤ P) : False := by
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
  · exact core3_half m F K D P Q hK5 hm hm2 hD2 hF4 hX hle hprod hsP
  · exact core3_half m F K D Q P hK5 hm hm2 hD2 hF4 hY hle (by rw [← hprod]; ring) hsQ

/-- Third family, for any cofactor `m` and any value `F` that the equation uses: `gcd(m, F) = 1`, every prime
of `m` above `4K`, `4 (K+2) F + m ≤ (K^2+K) m` and `m > 2K(K+1)` (with `K = 4t+1`) leave no `p, q > 2t`. -/
theorem family3 (m F K t p q : ℕ) (hK : K = 4 * t + 1) (ht : 1 ≤ t) (hm : 0 < m) (hcop : m.Coprime F)
    (hpr : ∀ r ∈ m.primeFactors, 4 * K < r) (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m)
    (hm2 : 2 * K * (K + 1) < m) (hp : 2 * t < p) (hq : 2 * t < q) :
    F * (2 * p + 1) * (2 * q + 1) ≠ K * m * p * q := by
  intro h
  have hPQ : m ∣ (2 * p + 1) * (2 * q + 1) := by
    have h1 : m ∣ F * ((2 * p + 1) * (2 * q + 1)) := by
      have e : F * ((2 * p + 1) * (2 * q + 1)) = m * (K * p * q) := by
        calc F * ((2 * p + 1) * (2 * q + 1)) = F * (2 * p + 1) * (2 * q + 1) := by ring
          _ = K * m * p * q := h
          _ = m * (K * p * q) := by ring
      rw [e]; exact dvd_mul_right _ _
    exact hcop.dvd_of_dvd_mul_left h1
  have small : ∀ a b : ℕ, 2 * a + 1 ≤ 4 * K → m ∣ (2 * a + 1) * (2 * b + 1) → m ≤ 2 * b + 1 := by
    intro a b hab hdvd
    have hc : m.Coprime (2 * a + 1) := by
      by_contra hc
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc
      have hrm : r ∣ m := dvd_trans hrd (Nat.gcd_dvd_left _ _)
      have hra : r ∣ 2 * a + 1 := dvd_trans hrd (Nat.gcd_dvd_right _ _)
      have hmem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm.ne'⟩
      have h1 := hpr r hmem
      have h2 := Nat.le_of_dvd (by omega) hra
      omega
    exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hdvd)
  have hsP := small p q
  have hsQ := small q p
  have hQP : m ∣ (2 * q + 1) * (2 * p + 1) := by rw [Nat.mul_comm]; exact hPQ
  have heqZ : 4 * (F : ℤ) * (2 * p + 1) * (2 * q + 1) =
      (K : ℤ) * m * ((2 * p + 1) - 1) * ((2 * q + 1) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at this
    linear_combination 4 * this
  have hsPZ : (2 * (p : ℤ) + 1) ≤ 4 * K → (m : ℤ) ≤ 2 * q + 1 := fun h' => by
    have := hsP (by exact_mod_cast h') hPQ; exact_mod_cast this
  have hsQZ : (2 * (q : ℤ) + 1) ≤ 4 * K → (m : ℤ) ≤ 2 * p + 1 := fun h' => by
    have := hsQ (by exact_mod_cast h') hQP; exact_mod_cast this
  have hKZ : (K : ℤ) = 4 * t + 1 := by exact_mod_cast hK
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hFcZ : 4 * ((K : ℤ) + 2) * F + m ≤ ((K : ℤ) * K + K) * m := by exact_mod_cast hFc
  have hm2Z : 2 * (K : ℤ) * (K + 1) < m := by exact_mod_cast hm2
  have hPZ : (K : ℤ) + 2 ≤ 2 * p + 1 := by
    have : (2 * t : ℤ) < p := by exact_mod_cast hp
    linarith
  have hQZ : (K : ℤ) + 2 ≤ 2 * q + 1 := by
    have : (2 * t : ℤ) < q := by exact_mod_cast hq
    linarith
  exact core3 m F K t _ _ _ htZ hKZ hmZ hFcZ hm2Z rfl heqZ hPZ hQZ hsPZ hsQZ

/-- Squarefree cofactors with at least three primes and `gcd(m, ∏ (2r+1)) > 1` give no fixed point. -/
def H1 : Prop := ∀ m p q : ℕ, Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1)) →
  (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * 2 ^ m.primeFactors.card + 1) * m * p * q

/-- Squarefree cofactors with at least three primes, `gcd(m, ∏ (2r+1)) = 1`, and some prime of `m` at most `4K`
or `∏ (2r+1) / m` above `2^ω + 1/(4(K+2))` or `m ≤ 2K(K+1)` (with `K = 4·2^ω+1`) give no fixed point. -/
def H2 : Prop := ∀ m p q : ℕ, Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1)) →
  ¬ ((∀ r ∈ m.primeFactors, 4 * (4 * 2 ^ m.primeFactors.card + 1) < r) ∧
    4 * ((4 * 2 ^ m.primeFactors.card + 1) + 2) * (∏ r ∈ m.primeFactors, (2 * r + 1)) + m ≤
      ((4 * 2 ^ m.primeFactors.card + 1) * (4 * 2 ^ m.primeFactors.card + 1) +
        (4 * 2 ^ m.primeFactors.card + 1)) * m ∧
    2 * (4 * 2 ^ m.primeFactors.card + 1) * ((4 * 2 ^ m.primeFactors.card + 1) + 1) < m) →
  (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * 2 ^ m.primeFactors.card + 1) * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  by_cases hc : m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1))
  · by_cases hfam : (∀ r ∈ m.primeFactors, 4 * (4 * 2 ^ m.primeFactors.card + 1) < r) ∧
        4 * ((4 * 2 ^ m.primeFactors.card + 1) + 2) * (∏ r ∈ m.primeFactors, (2 * r + 1)) + m ≤
          ((4 * 2 ^ m.primeFactors.card + 1) * (4 * 2 ^ m.primeFactors.card + 1) +
            (4 * 2 ^ m.primeFactors.card + 1)) * m ∧
        2 * (4 * 2 ^ m.primeFactors.card + 1) * ((4 * 2 ^ m.primeFactors.card + 1) + 1) < m
    · exact family3 m _ _ (2 ^ m.primeFactors.card) p q rfl Nat.one_le_two_pow hm0 hc hfam.1 hfam.2.1
        hfam.2.2 hpgt hqgt
    · exact h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hc hfam
  · exact h1 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hc

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1
