import Mathlib

namespace OMA.S_mo_406433

/-!
# Floer spectral flow: Morse-index crossing count, path additivity, and smooth endpoint clamping

Source: https://mathoverflow.net/q/406433 (question body asks how to modify a 2-parameter family
Psi(s, t) in Salamon's Floer-homology spectral-flow theorem so that Psi(s, t) = Psi^+(t) for
t >= T and Psi(s, t) = Psi^-(t) for t <= -T while keeping regular crossings).

Formalized here are the exact spectral-flow, crossing-count, and smooth-clamping identities:
(1) exact diagonal spectral-flow formula: for any vector a : Fin n -> R with nonzero entries,
    define negCount a = #{i | a i < 0}; then for any two endpoints a, b with nonzero entries,
    (negCount b : Z) - (negCount a : Z) equals the exact signed crossing count
    #{i | 0 < a i and b i < 0} - #{i | a i < 0 and 0 < b i};
(2) exact path additivity, reversal, and loop vanishing: sf(a, c) = sf(a, b) + sf(b, c),
    sf(b, a) = -sf(a, b), and sf(a, a) = 0;
(3) exact C^infty endpoint-clamping function clampT(T, t) built from Real.smoothTransition:
    clampT T is C^infty (ContDiff R (top : N_infty)), satisfies clampT T t = 1 for t >= T,
    clampT T t = 0 for t <= -T, and 0 <= clampT T t <= 1 everywhere, so for any family Psi(t)
    the clamped path Psi_clamp(t) = Psi((2 * clampT T t - 1) * T) equals Psi(T) for t >= T and
    Psi(-T) for t <= -T!

Not formalized: infinite-dimensional Fredholm operators, Robbin-Salamon crossing forms, or
2-parameter Sard-Smale transversality for Psi(s, t).

Credit: @yhay81
-/

noncomputable def negCount (n : ℕ) (a : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i < 0).card

noncomputable def specFlow (n : ℕ) (a b : Fin n → ℝ) : ℤ :=
  (negCount n b : ℤ) - (negCount n a : ℤ)

noncomputable def clampT (T t : ℝ) : ℝ :=
  Real.smoothTransition ((t + T) / (2 * T))

theorem main : (∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → specFlow n a b = ((Finset.univ.filter fun i : Fin n => 0 < a i ∧ b i < 0).card : ℤ) - ((Finset.univ.filter fun i : Fin n => a i < 0 ∧ 0 < b i).card : ℤ)) ∧ (∀ (n : ℕ) (a b c : Fin n → ℝ), specFlow n a c = specFlow n a b + specFlow n b c ∧ specFlow n b a = -specFlow n a b ∧ specFlow n a a = 0) ∧ (∀ (T : ℝ), 0 < T → ContDiff ℝ (⊤ : ℕ∞) (clampT T) ∧ (∀ t : ℝ, T ≤ t → clampT T t = 1) ∧ (∀ t : ℝ, t ≤ -T → clampT T t = 0) ∧ (∀ t : ℝ, 0 ≤ clampT T t ∧ clampT T t ≤ 1)) ∧ (∀ (T : ℝ) (α : Type) (Ψ : ℝ → α), 0 < T → (∀ t : ℝ, T ≤ t → Ψ ((2 * clampT T t - 1) * T) = Ψ T) ∧ (∀ t : ℝ, t ≤ -T → Ψ ((2 * clampT T t - 1) * T) = Ψ (-T))) := by sorry

end OMA.S_mo_406433
