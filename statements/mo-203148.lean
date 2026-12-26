import Mathlib

/-!
# Conjugation Action of `ℍˣ` on Pure Quaternions and Kernel `ℝˣ`

Source: https://mathoverflow.net/questions/203148 (question body noting that
for a definite quaternion algebra `D`, conjugation of `Dˣ` on totally imaginary
quaternions identifies `Dˣ / Fˣ` with `SO(3)`).

This statement formalizes the exact archimedean model over `Quaternion ℝ`:
for any nonzero quaternion `u : Quaternion ℝ` (`u ≠ 0`) and any pure quaternion
`q : Quaternion ℝ` (`q.re = 0`), conjugation `q ↦ u * q * u⁻¹`:
1. preserves the `3`-dimensional space of pure quaternions
   (`(u * q * u⁻¹).re = 0`),
2. preserves the positive-definite norm form
   `q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = Quaternion.normSq q` (giving a map into
   `O(3)`), and
3. acts trivially on all pure quaternions iff `u` is a real scalar
   (`u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0`), identifying the quotient `ℍˣ / ℝˣ`
   with its faithful image in `SO(3)`.

What is not formalized: definite quaternion algebras ramified at `{p, ∞}`,
Eichler orders, genus theta series, or the Jacquet–Langlands correspondence.

Credit: @yhay81
-/

namespace OMA.S_mo_203148

theorem main : ∀ (u : Quaternion ℝ), u ≠ 0 → (∀ q : Quaternion ℝ, q.re = 0 → (u * q * u⁻¹).re = 0 ∧ (u * q * u⁻¹).imI ^ 2 + (u * q * u⁻¹).imJ ^ 2 + (u * q * u⁻¹).imK ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ∧ ((∀ q : Quaternion ℝ, q.re = 0 → u * q * u⁻¹ = q) ↔ u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0) := by sorry

end OMA.S_mo_203148
