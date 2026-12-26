import Mathlib

/-!
# The Product Formula and Trace-Zero Hyperplane `L₀` in the Stark Conjecture

Source: https://mathoverflow.net/questions/300624 (question body on the
non-abelian Stark conjecture, noting that by the product formula
`exp_∞^{-1}(𝒪_Lˣ) ⊂ ℝ L_0` where `L_0 = {x ∈ L | tr_{L/ℚ}(x) = 0}`).

For any finite type `ι` (archimedean places `w ∣ ∞`) and positive local degree
weights `m : ι → ℕ` (`∀ w, 0 < m w`), define the trace-zero hyperplane
`L₀ := {x : ι → ℝ | ∑ w : ι, (m w : ℝ) * x w = 0}`. This statement formalizes:
1. **Product formula equivalence:** for every `x : ι → ℝ`,
   `(∏ w : ι, Real.exp (x w) ^ m w) = 1 ↔ ∑ w : ι, (m w : ℝ) * x w = 0`.
2. **Dirichlet unit-rank codimension `1`:** `L₀` is an `ℝ`-submodule of `ι → ℝ`,
   and whenever `Nonempty ι`, `Module.finrank ℝ L₀ + 1 = Fintype.card ι`
   (giving `r₁ + r₂ - 1`).
3. **Galois stability:** for any group `G` acting on `ι` preserving `m`
   (`∀ g w, m (g • w) = m w`), the induced action preserves `L₀`.

What is not formalized: Artin `L`-functions at `s = 1`, Stark regulators, or
the non-abelian Stark conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_300624

theorem main : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ), (∀ w : ι, 0 < m w) → let L0 : Submodule ℝ (ι → ℝ) := { carrier := {x | (∑ w : ι, (m w : ℝ) * x w) = 0}, add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *; rw [ha, hb, add_zero], zero_mem' := by simp, smul_mem' := fun c x hx ↦ by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [show (∑ w : ι, (m w : ℝ) * (c * x w)) = c * ∑ w : ι, (m w : ℝ) * x w by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hx, mul_zero] }; (∀ x : ι → ℝ, (∏ w : ι, Real.exp (x w) ^ m w) = 1 ↔ x ∈ L0) ∧ (Nonempty ι → Module.finrank ℝ L0 + 1 = Fintype.card ι) ∧ (∀ (G : Type) [Group G] [MulAction G ι], (∀ (g : G) (w : ι), m (g • w) = m w) → ∀ (g : G) (x : ι → ℝ), x ∈ L0 → (fun w ↦ x (g⁻¹ • w)) ∈ L0) := by sorry

end OMA.S_mo_300624
