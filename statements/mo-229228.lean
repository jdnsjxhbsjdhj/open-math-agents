import Mathlib

/-!
# Principal Unit Subgroup `1 + p^n ℤ_p` and Iwasawa Specialization Kernels

Source: https://mathoverflow.net/questions/229228 (question body on Kitagawa's
`Λ`-adic modular symbols for `Γ = 1 + p ℤ_p`, `Λ = ℤ_p⟦Γ⟧`, and specialization
morphisms `x_{k, ε} : Λ → ℤ_p` with kernel `P_{k, ε}`).

This statement formalizes two exact algebraic pillars:
1. **Principal units `1 + p^n ℤ_[p]`:** for every prime `p` and `n : ℕ` with
   `1 ≤ n`, the subset `{x : ℤ_[p] | ∃ a : ℤ_[p], x = 1 + (p : ℤ_[p]) ^ n * a}`
   contains `1`, consists entirely of units (`IsUnit x` with `‖x‖ = 1`), and is
   closed under multiplication and inversion.
2. **Specialization quotient and distinct prime ideals:** for any commutative
   ring `R` and `u : R`, the evaluation homomorphism
   `Polynomial.evalRingHom u : Polynomial R →+* R` is surjective with kernel
   `Ideal.span {Polynomial.X - Polynomial.C u}`, yielding a ring isomorphism
   `(Polynomial R ⧸ Ideal.span {Polynomial.X - Polynomial.C u}) ≃+* R`; and
   whenever `u₁ ≠ u₂`, `Polynomial.X - Polynomial.C u₁ ∉ Ideal.span {Polynomial.X - Polynomial.C u₂}`
   (so distinct specializations yield distinct prime ideals).

What is not formalized: completed group rings `ℤ_p⟦Γ⟧`, Kitagawa's `Λ`-adic
modular symbols, or control theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_229228

theorem main : (∀ (p n : ℕ) [Fact (Nat.Prime p)], 1 ≤ n → let U : Set ℤ_[p] := {x | ∃ a : ℤ_[p], x = 1 + (p : ℤ_[p]) ^ n * a}; (1 : ℤ_[p]) ∈ U ∧ (∀ x ∈ U, IsUnit x ∧ ‖x‖ = 1 ∧ x.inv ∈ U) ∧ (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)) ∧ (∀ (R : Type) [CommRing R] (u : R), Function.Surjective (Polynomial.evalRingHom u) ∧ RingHom.ker (Polynomial.evalRingHom u) = Ideal.span {Polynomial.X - Polynomial.C u} ∧ Nonempty ((Polynomial R ⧸ Ideal.span {Polynomial.X - Polynomial.C u}) ≃+* R) ∧ (∀ u₂ : R, u ≠ u₂ → Polynomial.X - Polynomial.C u ∉ Ideal.span {Polynomial.X - Polynomial.C u₂})) := by sorry

end OMA.S_mo_229228
