import Mathlib

/-!
# Torsion Exponent Divisibility `Tor(X) ∣ deg f` and Fermat Hypersurface Congruences

Source: https://mathoverflow.net/questions/445342 (question body noting that
a degree-`d` map `ℙ^n → X` implies `Tor(X) ∣ d`, and that `p^ν ≡ -1 (mod n)`
governs unirationality of the Fermat hypersurface `x_0^n + ⋯ + x_{N+1}^n = 0`
over `𝔽̄_p`).

This statement formalizes:
1. Projection-formula torsion bound: given abelian groups `A, B` (modeling
   `CH_0(X_K)` and `CH_0(ℙ^n_K)`) with degree maps `degA : A →+ ℤ`, `degB : B →+ ℤ`
   (`degB` injective), and maps `pull : A →+ B`, `push : B →+ A` satisfying
   `push (pull x) = d • x` and `degB (pull x) = d * degA x`, every
   degree-zero cycle `x ∈ degA.ker` satisfies `d • x = 0` (hence `addOrderOf x ∣ d`
   and `AddMonoid.exponent degA.ker ∣ d`).
2. Fermat congruence: if `n ∣ p ^ ν + 1`, then `n ∣ p ^ (2 * ν) - 1`, and for
   any element `u` in a finite field `F` of cardinality `p ^ (2 * ν)` (with `p`
   prime, `1 ≤ ν`), the norm `u ^ (p ^ ν + 1)` is fixed by `x ↦ x ^ (p ^ ν)`.

What is not formalized: Chow groups of Fermat hypersurfaces, decomposition of
the diagonal, or divisibility of `Tor(X_{2,p+1,p})` by `p`.

Credit: @yhay81
-/

namespace OMA.S_mo_445342

theorem main : (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (degA : A →+ ℤ) (degB : B →+ ℤ) (pull : A →+ B) (push : B →+ A) (d : ℕ), Function.Injective degB → (∀ x : A, push (pull x) = d • x) → (∀ x : A, degB (pull x) = (d : ℤ) * degA x) → (∀ x : A, x ∈ degA.ker → d • x = 0 ∧ addOrderOf x ∣ d) ∧ AddMonoid.exponent degA.ker ∣ d) ∧ (∀ (p ν n : ℕ), n ∣ p ^ ν + 1 → n ∣ p ^ (2 * ν) - 1) ∧ (∀ (p ν : ℕ) (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ (2 * ν) → ∀ u : F, (u ^ (p ^ ν + 1)) ^ (p ^ ν) = u ^ (p ^ ν + 1)) := by sorry

end OMA.S_mo_445342
