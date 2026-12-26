import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1
-- Credit: @tharunekam

/-!
# Positive density in every endpoint exponent band

A positive lower bound for the dyadic endpoint means forces many gap labels
in every rational power interval between the linear and quadratic scales.
The first hypothesis establishes this counting theorem. The second asks
whether an endpoint code with all of these positive densities can still
have a bounded positive mean at every sufficiently large horizon.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H2_R1

/-- A positive lower endpoint mean on late dyadic scales forces positive
lower density of the gap labels in each intrinsic power band. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ,
    (∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x) →
    ∀ m J : ℕ,
      (∀ n ≥ J, 4 ^ n ≤ m * (∑ i ∈ Finset.Icc 1 (4 ^ n), Nat.sqrt (4 ^ n / b i))) →
      (∀ p q t : ℕ, q ≤ p → p < t → t ≤ 2 * q →
      ∃ c L : ℕ, 0 < c ∧ ∀ H ≥ L,
        H ≤ c * ((Finset.Icc 1 H).filter
          (fun d => d ^ p < (b d) ^ q ∧ (b d) ^ q < d ^ t)).card)

/-- A code with a positive lower density in every band cannot also keep
its endpoint means in a compact positive interval. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ,
    (∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x) →
    (∀ p q t : ℕ, q ≤ p → p < t → t ≤ 2 * q →
      ∃ c L : ℕ, 0 < c ∧ ∀ H ≥ L,
        H ≤ c * ((Finset.Icc 1 H).filter
          (fun d => d ^ p < (b d) ^ q ∧ (b d) ^ q < d ^ t)).card) →
    ∀ m M U : ℕ, ∃ N ≥ U,
      let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
      m * S < N ∨ M * N < S

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H2 := by
  intro density critical b consistent m M U
  by_contra failed
  have lower (n : ℕ) (hn : U ≤ n) :
      4 ^ n ≤ m * (∑ i ∈ Finset.Icc 1 (4 ^ n), Nat.sqrt (4 ^ n / b i)) := by
    have horizon (j : ℕ) : j ≤ 4 ^ j := by
      induction j with
      | zero => decide
      | succ j ih =>
        have positive : 0 < (4 : ℕ) ^ j := Nat.pow_pos (by decide)
        rw [pow_succ]
        omega
    exact Nat.le_of_not_gt (fun bad => failed ⟨4 ^ n, hn.trans (horizon n), Or.inl bad⟩)
  exact failed (critical b consistent (density b consistent m U lower) m M U)

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H2_R1
