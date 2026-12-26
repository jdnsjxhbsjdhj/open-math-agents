import Mathlib

/-!
# Forgetful Map from Arithmetic `c₁` to Singular Cohomology

Source: https://mathoverflow.net/questions/230680 (question body and comments
noting the forgetful homomorphism from arithmetic Chow/Picard classes to
singular cohomology `H²(X(ℂ), ℝ)` respecting first Chern classes).

Given an abelian group `Pic` (modeling arithmetic line bundles / `CĤ¹(𝒳)`),
an `ℝ`-vector space `H2` (modeling `H²(X(ℂ), ℝ)`), a forgetful additive
homomorphism `f : Pic →+ H2`, and an arithmetic first Chern class map
`c1 : Pic →+ Pic` (identity in `CĤ¹`):
1. `f` preserves vanishing: `c1 L = 0 → f (c1 L) = 0`.
2. `f` kills all torsion classes: if `∃ n : ℕ, 0 < n ∧ n • L = 0`, then
   `f L = 0` in `H2` (since `H2` is an `ℝ`-vector space).
3. Canonical-class compatibility: `f (-L) = -f L`, and for any `L` with
   `n • L = m • K` (`n > 0`), `f L = ((m : ℝ) / n) • f K`.
4. If `f` is also a `ℚ`-linear map into `H2`, then `f` factors through the
   `ℤ`-torsion-free quotient `Pic ⧸ {L | ∃ n : ℕ, 0 < n ∧ n • L = 0}`.

What is not formalized: Arakelov geometry, Kähler currents, or the Calabi–Yau
theorem on arithmetic varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_230680

theorem main : ∀ (Pic H2 : Type) [AddCommGroup Pic] [AddCommGroup H2] [Module ℝ H2] (f : Pic →+ H2), (∀ L : Pic, (∃ n : ℕ, 0 < n ∧ n • L = 0) → f L = 0) ∧ (∀ L : Pic, f (-L) = -f L) ∧ (∀ (n : ℕ) (m : ℤ) (L K : Pic), 0 < n → n • L = m • K → f L = ((m : ℝ) / (n : ℝ)) • f K) ∧ (let T : AddSubgroup Pic := { carrier := {L | ∃ n : ℕ, 0 < n ∧ n • L = 0}, add_mem' := fun ⟨n, hn, hnx⟩ ⟨m, hm, hmy⟩ ↦ ⟨n * m, Nat.mul_pos hn hm, by rw [nsmul_add, mul_nsmul, hnx, smul_zero, zero_add, mul_nsmul', hmy, smul_zero]⟩, zero_mem' := ⟨1, Nat.one_pos, by simp⟩, neg_mem' := fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, by rw [smul_neg, hnx, neg_zero]⟩ }; ∃ fbar : (Pic ⧸ T) →+ H2, ∀ L : Pic, fbar (QuotientAddGroup.mk L) = f L) := by sorry

end OMA.S_mo_230680
