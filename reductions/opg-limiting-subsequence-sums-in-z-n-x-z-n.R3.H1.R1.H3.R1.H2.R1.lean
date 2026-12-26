import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1_H2_R1

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1

def H1 : Prop :=
  ∀ n t : ℕ, n ≤ 300 → 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → 3 * Nat.card K < 2 * (t + 1) →
        ∀ P : AddSubgroup (ZMod n × ZMod n), K < P →
        ∀ s : ℕ, 2 ≤ s → Nat.card {i // a i ∈ P ∧ a i ∉ K} + 1 = n + s →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            (s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} ∨ Nat.card P ≤ n * Nat.card H) →
            2 * Nat.card P * (Nat.card {i // a i ∈ H ∧ a i ∉ K} + 1)
              < n * Nat.card H * (s + 2)) →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} < s) →
          n * Nat.card K * (s + 2) ≤ 2 * Nat.card {x // ∃ J : Finset (Fin (n - 1 + t)),
            (∀ i ∈ J, a i ∈ P ∧ a i ∉ K) ∧ x - ∑ i ∈ J, a i ∈ K}

def H2 : Prop :=
  ∀ n t : ℕ, 300 < n → 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → 3 * Nat.card K < 2 * (t + 1) →
        ∀ P : AddSubgroup (ZMod n × ZMod n), K < P →
        ∀ s : ℕ, 2 ≤ s → Nat.card {i // a i ∈ P ∧ a i ∉ K} + 1 = n + s →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            (s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} ∨ Nat.card P ≤ n * Nat.card H) →
            2 * Nat.card P * (Nat.card {i // a i ∈ H ∧ a i ∉ K} + 1)
              < n * Nat.card H * (s + 2)) →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} < s) →
          n * Nat.card K * (s + 2) ≤ 2 * Nat.card {x // ∃ J : Finset (Fin (n - 1 + t)),
            (∀ i ∈ J, a i ∈ P ∧ a i ∉ K) ∧ x - ∑ i ∈ J, a i ∈ K}

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1.H2 := by
  intro h1 h2 n t
  by_cases hle : n ≤ 300
  · exact h1 n t hle
  · exact h2 n t (by omega)

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1_H2_R1
