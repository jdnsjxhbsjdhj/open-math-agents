import Mathlib

/- Conditional symbol obstruction for twisted differential operators. In an exhaustive order filtration, assume the obstruction to lifting a symbol is the twist offset times an injective map and vanishes on global lifts. Then every global operator has order zero off the half canonical twist. The geometric obstruction formula and injectivity on Bun G are inputs. -/
namespace OMA.S_mo_298674

theorem main : ∀ (D V W : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (F : ℕ → Set D)
    (σ : ℕ → D → V) (δ : ℕ → V →ₗ[ℂ] W) (t : ℂ),
    (∀ P, ∃ n, P ∈ F n) →
    (∀ n P, P ∈ F (n + 1) → σ n P = 0 → P ∈ F n) →
    (∀ n, Function.Injective (δ n)) →
    (∀ n P, P ∈ F (n + 1) → (2 * t - 1) • δ n (σ n P) = 0) →
    t ≠ 1 / 2 → ∀ P, P ∈ F 0 := by
  sorry

end OMA.S_mo_298674
