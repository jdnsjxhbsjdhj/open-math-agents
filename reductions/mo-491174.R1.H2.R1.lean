import OMAReductions.R_mo_491174_R1

/-!
Split tail 1 < q at q = 301.
-/

namespace OMA.R_mo_491174_R1_H2_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 301 → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)

def H2 : Prop :=
  ∀ q : ℕ, 301 < q → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)

theorem main : H1 → H2 → OMA.R_mo_491174_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 301
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_mo_491174_R1_H2_R1
