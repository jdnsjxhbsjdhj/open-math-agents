/-
Serre dualizing complex ω_X[-n]: shift concentration, pairing symmetry, and CY odd-dim vanishing

Source: https://mathoverflow.net/questions/413729
The question recalls that for a smooth n-dimensional scheme X, the Serre
dualizing complex satisfies S_X ≅ ω_X[-n] (and restricts along open embeddings
j : U -> X via j^* S_X), and asks for a local analytic characterization of
S_X on singular schemes (a comment cites Hartshorne's Residues and Duality
characterization of stalks via local cohomology).

We formalize the exact homological-algebra, duality, and localization core:
1. Shift concentration of ω_X[-n] in degree n:
   Defining the shifted complex object shiftObj n ω i := if i = n then ω else 0
   (with ω_X in cohomological degree n, modeling S_X = ω_X[-n]):
   - H^i(S_X) = 0 (Subsingleton) for ALL i ≠ n;
   - H^n(S_X) ≃ₗ[k] ω!
2. Serre duality pairing symmetry (h^i(F) = h^{n - i}(F^∨ ⊗ ω_X)):
   Given finite-dimensional k-vector spaces H : Fin (n + 1) → Type v and
   nondegenerate bilinear pairings mul i j (i + j = n) : H i →ₗ H j →ₗ k:
   - Exact dimension symmetry: finrank (H i) = finrank (H (n - i)) for ALL i ≤ n!
   - Euler characteristic duality: ∑_{i=0}^n (-1)^i * finrank (H i) =
     (-1)^n * ∑_{i=0}^n (-1)^i * finrank (H (n - i))!
   - Odd-dimensional Calabi-Yau corollary (ω_X ≅ O_X, so h^i = h^{n-i}, n odd):
     ∑_{i=0}^n (-1)^i * b i = 0 (in particular χ(O_X) = 0 for every CY 3-fold!).
3. Open/stalk localization invariance of the Gorenstein/smooth dualizing module:
   For any commutative ring R and any multiplicative submonoid S ⊆ R, both R
   and its localization R_S = Localization S are self-dual rank-1 modules:
   Module.Dual R R ≃ₗ[R] R and Module.Dual R_S R_S ≃ₗ[R_S] R_S!

Not formalized: constructing Grothendieck-Serre's dualizing complex f^! k on
arbitrary finite-type schemes or analytic local cohomology sheaves.

Conventions: Explicit universes u, v; localization via Localization S;
duality via Module.Dual and LinearMap.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_413729

universe u v

/-- Shifted dualizing complex ω_X[-n] concentrated in degree n. -/
def shiftObj (k : Type u) [CommRing k] (ω : Type v) (n i : ℕ) : Type v :=
  if i = n then ω else PUnit

theorem main : (∀ (k : Type u) [Field k] (ω : Type v) [AddCommGroup ω] [Module k ω] (n : ℕ), (∀ i : ℕ, i ≠ n → Subsingleton (shiftObj k ω n i)) ∧ Nonempty (shiftObj k ω n n ≃ ω)) ∧ (∀ (k : Type u) [Field k] (n : ℕ) (H : Fin (n + 1) → Type v) [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] [∀ i, FiniteDimensional k (H i)] (pair : ∀ i j : Fin (n + 1), i.1 + j.1 = n → H i →ₗ[k] H j →ₗ[k] k), (∀ i j (h : i.1 + j.1 = n) x, (∀ y, pair i j h x y = 0) → x = 0) → (∀ i j (h : i.1 + j.1 = n) y, (∀ x, pair i j h x y = 0) → y = 0) → ∀ i : Fin (n + 1), Module.finrank k (H i) = Module.finrank k (H ⟨n - i.1, by omega⟩)) ∧ (∀ (n : ℕ) (b : Fin (n + 1) → ℤ), ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b i = (-1 : ℤ) ^ n * ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b ⟨n - i.1, by omega⟩) ∧ (∀ (n : ℕ) (b : Fin (n + 1) → ℤ), Odd n → (∀ i : Fin (n + 1), b i = b ⟨n - i.1, by omega⟩) → ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b i = 0) ∧ (∀ (R : Type u) [CommRing R] (S : Submonoid R), Nonempty (Module.Dual R R ≃ₗ[R] R) ∧ Nonempty (Module.Dual (Localization S) (Localization S) ≃ₗ[Localization S] Localization S)) := by sorry

end OMA.S_mo_413729
