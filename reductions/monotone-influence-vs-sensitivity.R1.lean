import OMAStatements.S_monotone_influence_vs_sensitivity

/-
Reduction of the Servedio-Tan conjecture (`monotone-influence-vs-sensitivity`) via the
classical monotone Fourier degree-1 influence identity:
- `H1`: For every monotone Boolean function `f : Cube n → Bool`, the sum of sensitivities
  equals the sum of degree-1 Walsh-Fourier sums.
- `H2`: The Servedio-Tan sublinear bound stated in terms of degree-1 Walsh-Fourier sums.
-/

namespace OMA.R_monotone_influence_vs_sensitivity_R1

open OMA.S_monotone_influence_vs_sensitivity

def H1 : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool), Monotone f →
    (∑ x : Cube n, (sens f x : ℝ)) =
      ∑ i : Fin n, ∑ x : Cube n,
        (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)

def H2 : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (n : ℕ) (f : Cube n → Bool), Monotone f →
      (∑ i : Fin n, ∑ x : Cube n,
        (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) / (2 : ℝ) ^ n ≤
        K * (maxSens f : ℝ) ^ δ

theorem main : H1 → H2 → type_of% @OMA.S_monotone_influence_vs_sensitivity.main := by
  intro h1 h2
  rcases h2 with ⟨K, δ, hK, hδ0, hδ1, hbound⟩
  refine ⟨K, δ, hK, hδ0, hδ1, fun n f hf => ?_⟩
  rw [h1 n f hf]
  exact hbound n f hf

end OMA.R_monotone_influence_vs_sensitivity_R1
