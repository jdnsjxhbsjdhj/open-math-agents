import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1

/-!
# Exponential Cutoff Monotonicity (`K ≤ 2^K`) and `K = 1` vs. Dyadic `2^r` Split for `Erdos200.erdos_200.R1.H2.R1.H2`

Unconditionally proves that `K₁ ≤ K₂` implies `2 ^ (K₁ * k) ≤ 2 ^ (K₂ * k)`, so any sieve
threshold `L` valid at cutoff `2 ^ (K₂ * k)` is also valid at cutoff `2 ^ (K₁ * k)`.
Dominating every `K ≥ 2` by `2 ^ K` splits `Erdos200.erdos_200.R1.H2.R1.H2` cleanly into:
- `H1`: base exponential cutoff `K = 1` (`< 2 ^ k`);
- `H2`: dyadic exponential cutoffs `K = 2 ^ r` (`1 ≤ r`).
-/

namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2

open OMA.R_Erdos200_erdos_200_R1_H2_R1

/-- Base exponential cutoff `K = 1` (`< 2 ^ k`). -/
def H1 : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧
    ∀ a b k : ℕ, L ≤ k → k ≤ a → 0 < b → a.Coprime (primorial (k - 1)) →
      a + (k - 1) * (primorial (k - 1) * b) < 2 ^ k →
      ∃ i < k, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        p ∣ a + i * (primorial (k - 1) * b) ∧
        p * p ≤ a + i * (primorial (k - 1) * b)

/-- Dyadic exponential cutoffs `K = 2 ^ r` (`1 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ L : ℕ, 2 ≤ L ∧
    ∀ a b k : ℕ, L ≤ k → k ≤ a → 0 < b → a.Coprime (primorial (k - 1)) →
      a + (k - 1) * (primorial (k - 1) * b) < 2 ^ (2 ^ r * k) →
      ∃ i < k, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        p ∣ a + i * (primorial (k - 1) * b) ∧
        p * p ≤ a + i * (primorial (k - 1) * b)

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R1_H2_R1.H2 := by
  intro h1 hdyad K hK
  by_cases hK1 : K = 1
  · subst hK1
    obtain ⟨L, hL, hcov⟩ := h1
    refine ⟨L, hL, fun a b k hk hka hb hcop hlt => ?_⟩
    exact hcov a b k hk hka hb hcop (by simpa only [one_mul] using hlt)
  · obtain ⟨L, hL, hcov⟩ := hdyad K (by omega)
    have hle : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨L, hL, fun a b k hk hka hb hcop hlt => ?_⟩
    have hpow : 2 ^ (K * k) ≤ 2 ^ (2 ^ K * k) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right k hle)
    exact hcov a b k hk hka hb hcop (lt_of_lt_of_le hlt hpow)

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2
