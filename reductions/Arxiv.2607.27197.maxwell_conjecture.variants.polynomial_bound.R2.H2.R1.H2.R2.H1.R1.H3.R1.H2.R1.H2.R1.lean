import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Decouple the discrete integer-to-integer bit-size compression and conditioning
transfer into two independent statements:
1. H1: Unconditional existence, for every n >= 4, of a single nonzero,
   non-neutral, injective integer charge configuration with linear bit-size
   having at least one well-conditioned equilibrium.
2. H2: Pure polynomial upper bound on the cardinality of any finite set of
   nondegenerate equilibria of a nonzero, non-neutral, injective integer
   charge configuration for n >= 4, removing all conditioning, fderiv, and
   target-configuration transfer structure.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Unconditional existence of a single well-conditioned equilibrium for a
linear-bit-size nonzero, non-neutral, injective integer configuration for every n >= 4. -/
def H1 : Prop :=
  ∃ B₀ : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∃ (q : Fin n → ℤ) (a₀ : Fin n → Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)),
      (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧ Function.Injective a₀ ∧
      (∀ j, (|q j| : ℝ) ≤ (2 : ℝ) ^ (B₀ * n)) ∧
      (∀ j k, (|a₀ j k| : ℝ) ≤ (2 : ℝ) ^ (B₀ * n)) ∧
      (let qR : Fin n → ℝ := fun j => (q j : ℝ)
       let aR : Fin n → EuclideanSpace ℝ (Fin 3) :=
         fun j => WithLp.toLp 2 (fun k => (a₀ j k : ℝ))
       x ∈ equilibria qR aR ∧
       let F := fun y : EuclideanSpace ℝ (Fin 3) =>
         ∑ j, (qR j / ‖y - aR j‖ ^ 3) • (y - aR j)
       let A := ∑ j, |qR j| / ‖x - aR j‖ ^ 2
       ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
         A * ‖v‖ ≤ (2 : ℝ) ^ (B₀ * n) * ‖x - aR j‖ * ‖fderiv ℝ F x v‖)

/-- Pure polynomial upper bound on the number of nondegenerate equilibria of
any nonzero, non-neutral, injective integer charge configuration for n >= 4. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (p₀ : Fin n → ℤ) (b₀ : Fin n → Fin 3 → ℤ)
      (S₀ : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ j, p₀ j ≠ 0) → (∑ j, p₀ j) ≠ 0 → Function.Injective b₀ →
      (let pR : Fin n → ℝ := fun j => (p₀ j : ℝ)
       let bR : Fin n → EuclideanSpace ℝ (Fin 3) :=
         fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))
       ∀ x ∈ S₀, x ∈ nondegenerateEquilibria pR bR) →
      S₀.card ≤ C * n ^ d

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨B₀, h1⟩ ⟨C, d, h2⟩
  let B : ℕ := max B₀ C
  let d' : ℕ := max d 1
  refine ⟨B, d', ?_⟩
  intro n hn p₀ b₀ S₀ hp₀ hsum₀ hb₀ hS₀
  obtain ⟨q, a₀, x, hq, hqsum, hainj, hqbd, habd, hxeq, hcond⟩ := h1 n hn
  have hS₀_le : S₀.card ≤ C * n ^ d := h2 n hn p₀ b₀ S₀ hp₀ hsum₀ hb₀ hS₀
  have hn_pos : 0 < n := by omega
  have hpow_n : n ≤ n ^ d' := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ d' := Nat.pow_le_pow_right hn_pos (le_max_right d 1)
  have hpow_d : n ^ d ≤ n ^ d' := Nat.pow_le_pow_right hn_pos (le_max_left d 1)
  have hB₀_le : B₀ * n ≤ B * n ^ d' :=
    Nat.mul_le_mul (le_max_left B₀ C) hpow_n
  have hC_le : C * n ^ d ≤ B * n ^ d' :=
    Nat.mul_le_mul (le_max_right B₀ C) hpow_d
  have htwo_le : (2 : ℝ) ^ (B₀ * n) ≤ (2 : ℝ) ^ (B * n ^ d') :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hB₀_le
  refine ⟨q, a₀, {x}, hq, hqsum, hainj, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hqbd j).trans htwo_le
  · intro j k
    exact (habd j k).trans htwo_le
  · refine ⟨?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact hxeq
    · intro y hy
      rw [Finset.mem_singleton.mp hy]
      dsimp only
      intro v j
      have hc := hcond v j
      exact hc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htwo_le (norm_nonneg _)) (norm_nonneg _))
  · simpa using hS₀_le.trans hC_le

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
