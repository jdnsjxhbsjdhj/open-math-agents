import OMAReductions.R_mse_95119_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_95119_R1_H1_R1

/-- Finiteness of the indices passing both modular tests. -/
def H1 : Prop :=
  {k : ℕ |
    let b : ℕ := 6 ^ 2 ^ (2 * k)
    let p : ℕ := b ^ 2 + 1
    (-1 - 2 * (b : ZMod p)) ^ (p / 2) = -1 ∧
    (5 : ZMod p) ^ (p / 4) = (b : ZMod p)}.Finite

/-- The quadratic character of the auxiliary value for a prime of the given shape. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 2 = 0 → b % 5 = 1 → (b ^ 2 + 1).Prime →
    (-1 - 2 * (b : ZMod (b ^ 2 + 1))) ^ ((b ^ 2 + 1) / 2) = -1

/-- The sign in the quartic test follows from the auxiliary quadratic character. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 5 = 2 → ∀ i : ZMod p,
    i ^ 2 = -1 → (-1 - 2 * i) ^ (p / 2) = -1 → (5 : ZMod p) ^ (p / 4) = i

theorem main : H1 → H2 → H3 → OMA.R_mse_95119_R1.H1 := by
  intro h1 h2 h3
  refine h1.subset ?_
  intro k hk
  let b : ℕ := 6 ^ 2 ^ (2 * k)
  let p : ℕ := b ^ 2 + 1
  have he : 0 < (2 : ℕ) ^ (2 * k) := by positivity
  have hb2 : b % 2 = 0 := by
    simp [b, Nat.pow_mod, zero_pow (Nat.ne_of_gt he)]
  have hb5 : b % 5 = 1 := by
    simp [b, Nat.pow_mod]
  have hp : p.Prime := by
    change (36 ^ 2 ^ (2 * k) + 1).Prime at hk
    rw [show (36 : ℕ) = 6 ^ 2 by decide, ← pow_mul, Nat.mul_comm (2 : ℕ), pow_mul] at hk
    exact hk
  have hp4 : p % 4 = 1 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hb2
    change (b ^ 2 + 1) % 4 = 1
    rw [hu, mul_pow]
    omega
  have hp5 : p % 5 = 2 := by
    change (b ^ 2 + 1) % 5 = 2
    simp [Nat.add_mod, Nat.pow_mod, hb5]
  have hi : (b : ZMod p) ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self p)
  have hβ := h2 b hb2 hb5 hp
  exact ⟨hβ, h3 p hp hp4 hp5 _ hi hβ⟩

end OMA.R_mse_95119_R1_H1_R1
