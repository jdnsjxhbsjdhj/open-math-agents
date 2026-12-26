import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num) →
    ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ≠
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 2457600 ≤ p →
    (p : ℤ) ∣ (bernoulli (p - 3)).num →
    ((p : ℤ) ^ 2) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) →
    ∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 = 0 →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0 →
    3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ +
      (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ ^ 3 = 0 →
    (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹ = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num) →
    ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ≠
      (p : ZMod (p ^ 4)) ^ 2 *
        ∑ k ∈ Ico 1 (p / 2 + 1), (((k * (p - k) : ℕ) : ZMod (p ^ 4))⁻¹) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
