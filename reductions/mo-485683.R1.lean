import OMAStatements.S_mo_485683
import Mathlib

-- Credit: @bigdegenenergy

/-!
Local-to-global and basis-WOT-to-SOT reduction for `OMA.S_mo_485683.main`.

We decompose the construction of a strongly continuous one-parameter trace-scaling
action on `N = L(G) ⊗ B(l2(N))` into three independent components:
- `H1`: every star-algebra automorphism of a concrete von Neumann algebra on `H G ℕ`
  preserves operator positivity and is norm-contractive.
- `H2`: any local one-parameter trace-scaling family on `(-δ, δ)` that is weakly
  continuous at `0` on orthonormal basis vectors extends to a global strongly
  continuous one-parameter trace-scaling action on `ℝ`.
- `H3`: under the hypotheses of `OMA.S_mo_485683.main`, such a local basis-WOT
  trace-scaling family exists on some `(-δ, δ)` with `0 < δ`.
-/

namespace OMA.R_mo_485683_R1

open OMA.S_mo_485683
open scoped InnerProductSpace

/-- Every star-algebra automorphism of a von Neumann algebra on `H G ℕ` preserves
positivity and does not increase operator norm. -/
def H1 : Prop :=
  ∀ (G : Type) (N : VonNeumannAlgebra (H G ℕ))
    (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (T : N.toStarSubalgebra),
    ((T : Op G ℕ).IsPositive → (a T : Op G ℕ).IsPositive) ∧
    ‖(a T : Op G ℕ)‖ ≤ ‖(T : Op G ℕ)‖

/-- Any local trace-scaling one-parameter family that is WOT-continuous at `0` on
basis vectors extends to a global SOT-continuous trace-scaling action of `ℝ`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (N : VonNeumannAlgebra (H G ℕ)),
    (∀ (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra),
      ((T : Op G ℕ).IsPositive → (a T : Op G ℕ).IsPositive) ∧
      ‖(a T : Op G ℕ)‖ ≤ ‖(T : Op G ℕ)‖) →
    ∀ (δ : ℝ), 0 < δ →
    ∀ (b : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)),
      (∀ T, b 0 T = T) →
      (∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T)) →
      (∀ t, |t| < δ → ScalesTrace (b t) (Real.exp t)) →
      (∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
        Filter.Tendsto
          (fun t => ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ)
          (nhds 0)
          (nhds ⟪basisVector v, (T : Op G ℕ) (basisVector w)⟫_ℂ)) →
      ∃ a : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra),
        (∀ T, a 0 T = T) ∧
        (∀ s t T, a (s + t) T = a s (a t T)) ∧
        (∀ t, ScalesTrace (a t) (Real.exp t)) ∧
        ∀ (T : N.toStarSubalgebra) (ξ : H G ℕ),
          Continuous (fun t => (a t T : Op G ℕ) ξ)

/-- Under the hypotheses of `OMA.S_mo_485683.main`, there exists a local trace-scaling
one-parameter family on `(-δ, δ)` that is WOT-continuous at `0` on basis vectors. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G]
    (M : VonNeumannAlgebra (H G Unit)) (N : VonNeumannAlgebra (H G ℕ)),
    (∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) →
    (M : Set (Op G Unit)) = bicommutant (translations G Unit) →
    (N : Set (Op G ℕ)) = bicommutant (translations G ℕ ∪ matrixUnits G) →
    ¬ HasCartan M →
    (∀ r > (0 : ℝ), ∃ a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra,
      ScalesTrace a r) →
    ∃ (δ : ℝ), 0 < δ ∧
    ∃ (b : ℝ → (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)),
      (∀ T, b 0 T = T) ∧
      (∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T)) ∧
      (∀ t, |t| < δ → ScalesTrace (b t) (Real.exp t)) ∧
      ∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
        Filter.Tendsto
          (fun t => ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ)
          (nhds 0)
          (nhds ⟪basisVector v, (T : Op G ℕ) (basisVector w)⟫_ℂ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_485683.main := by
  intro h1 h2 h3 G _ _ M N hICC hM hN hNoCartan hFund
  obtain ⟨δ, hδ, b, hb0, hbadd, hbscale, hbwot⟩ :=
    h3 G M N hICC hM hN hNoCartan hFund
  exact h2 G N (h1 G N) δ hδ b hb0 hbadd hbscale hbwot

end OMA.R_mo_485683_R1
