import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1

/-!
Split H1 interval 0 < K at K = 300.
-/

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ K : ℕ, 0 < K → K ≤ 300 → ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      C ^ 3 * N * (Nat.log 3 N) ^ (3 * D) < B.card ^ 3 →
      ∃ q r z₀ : ℕ, 0 < q ∧ r % q = (p * (z₀ * z₀)) % q ∧
        ((∃ L : ℕ, 2 * p * q ≤ L ∧ 16 * p * r ≤ L * L ∧
            ∀ x ≤ L, ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * x) ∨
         (∃ q₁ q₂ L₁ L₂ : ℕ, 0 < q₁ ∧ 0 < q₂ ∧ Nat.Coprime q₁ q₂ ∧
            (∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂, ∀ y₁ ≤ L₁, ∀ y₂ ≤ L₂,
              q₁ * x₁ + q₂ * x₂ = q₁ * y₁ + q₂ * y₂ → x₁ = y₁ ∧ x₂ = y₂) ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₁ ^ 3 ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₂ ^ 3 ∧
            N * (Nat.log 3 N) ^ (6 * K) ≤ L₁ * L₂ ∧
            (p * q) ^ 3 * (Nat.log 3 N) ^ (6 * K) ≤ N ∧
            (p * (r + q * (q₁ * L₁ + q₂ * L₂))) ^ 3 ≤ N ^ 4 * (Nat.log 3 N) ^ (12 * K) ∧
            ∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂,
              ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * (q₁ * x₁ + q₂ * x₂)))

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      C ^ 3 * N * (Nat.log 3 N) ^ (3 * D) < B.card ^ 3 →
      ∃ q r z₀ : ℕ, 0 < q ∧ r % q = (p * (z₀ * z₀)) % q ∧
        ((∃ L : ℕ, 2 * p * q ≤ L ∧ 16 * p * r ≤ L * L ∧
            ∀ x ≤ L, ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * x) ∨
         (∃ q₁ q₂ L₁ L₂ : ℕ, 0 < q₁ ∧ 0 < q₂ ∧ Nat.Coprime q₁ q₂ ∧
            (∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂, ∀ y₁ ≤ L₁, ∀ y₂ ≤ L₂,
              q₁ * x₁ + q₂ * x₂ = q₁ * y₁ + q₂ * y₂ → x₁ = y₁ ∧ x₂ = y₂) ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₁ ^ 3 ∧
            N * (Nat.log 3 N) ^ (9 * K) ≤ L₂ ^ 3 ∧
            N * (Nat.log 3 N) ^ (6 * K) ≤ L₁ * L₂ ∧
            (p * q) ^ 3 * (Nat.log 3 N) ^ (6 * K) ≤ N ∧
            (p * (r + q * (q₁ * L₁ + q₂ * L₂))) ^ 3 ≤ N ^ 4 * (Nat.log 3 N) ^ (12 * K) ∧
            ∀ x₁ ≤ L₁, ∀ x₂ ≤ L₂,
              ∃ S ⊆ B, S.Nonempty ∧ (∑ b ∈ S, b) = r + q * (q₁ * x₁ + q₂ * x₂)))

theorem main : H1 → H2 → OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 300
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R1_H1_R1
