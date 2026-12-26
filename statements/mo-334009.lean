import Mathlib

/-!
# Shifted Mapping Cone `Cone(r)[-1]` and Short Exact Sequence of Complexes

Source: https://mathoverflow.net/questions/334009 (question body defining
Landsburg's higher Chow complex of a pair as `z^*(X, Y; .) := Cone(r)[-1]`
for a restriction morphism `r : z^*(X; .)_Y → z^*(Y; .)`).

Given cochain complexes `(A, dA)` and `(B, dB)` of `R`-modules (indexed by
`ℤ`, with `dA (n+1) ∘ₗ dA n = 0`, `dB (n+1) ∘ₗ dB n = 0`) and a cochain map
`r : ∀ n : ℤ, A n →ₗ[R] B n` satisfying `dB n ∘ₗ r n = r (n + 1) ∘ₗ dA n`:
Define `C n := A n × B (n - 1)` with differential
`δ n (a, b) := (dA n a, r n a - dB (n - 1) b)`.
(Identifying `B (n - 1 + 1)` with `B n` via `sub_add_cancel`.)
This statement proves:
1. `δ` is a differential: `δ (n + 1) (δ n (a, b)) = 0`.
2. `incl b := (0, b)` is an injective chain map from the shifted complex
   `(B[-1], -dB)` into `(C, δ)`.
3. `proj (a, b) := a` is a surjective chain map from `(C, δ)` onto `(A, dA)`.
4. Exactness: `LinearMap.range (incl n) = LinearMap.ker (proj n)`.

What is not formalized: Bloch's higher Chow complexes, Serre intersection
multiplicities, or the moving lemma for pairs `(X, Y)`.

Credit: @yhay81
-/

namespace OMA.S_mo_334009

theorem main : ∀ (R : Type) [CommRing R] (A B : ℤ → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)] (dA : ∀ n : ℤ, A n →ₗ[R] A (n + 1)) (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1)) (r : ∀ n : ℤ, A n →ₗ[R] B n), (∀ n a, dA (n + 1) (dA n a) = 0) → (∀ n b, dB (n + 1) (dB n b) = 0) → (∀ n a, dB n (r n a) = r (n + 1) (dA n a)) → ∃ (δ : ∀ n : ℤ, (A n × B (n - 1)) →ₗ[R] (A (n + 1) × B ((n + 1) - 1))) (incl : ∀ n : ℤ, B (n - 1) →ₗ[R] (A n × B (n - 1))) (proj : ∀ n : ℤ, (A n × B (n - 1)) →ₗ[R] A n), (∀ n p, δ (n + 1) (δ n p) = 0) ∧ (∀ n, Function.Injective (incl n)) ∧ (∀ n, Function.Surjective (proj n)) ∧ (∀ n, LinearMap.range (incl n) = LinearMap.ker (proj n)) ∧ (∀ n a b, (proj (n + 1)) (δ n (a, b)) = dA n a) ∧ (∀ n (b : B (n - 1)), δ n (incl n b) = incl (n + 1) (-(cast (congrArg B (by omega : n - 1 + 1 = (n + 1) - 1)) (dB (n - 1) b)))) := by sorry

end OMA.S_mo_334009
