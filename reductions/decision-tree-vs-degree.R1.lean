import OMAStatements.S_decision_tree_vs_degree

/-
Reduction of `decision-tree-vs-degree` (`D(f) ≤ C * deg(f)^2`) from the `{0, 1}` multilinear
monomial basis (`DegLE`) to the Walsh-Fourier `±1` orthogonality characterization:
- `H1`: Every Boolean function with `DegLE f d` has vanishing Walsh-Fourier coefficients on
  all subsets `S : Finset (Fin n)` of cardinality `S.card > d`.
- `H2`: Every Boolean function whose Walsh-Fourier coefficients vanish above degree `d` is
  computed by a decision tree of depth at most `C * d^2`.
-/

namespace OMA.R_decision_tree_vs_degree_R1

open OMA.S_decision_tree_vs_degree

def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (d : ℕ), DegLE f d →
    ∀ S : Finset (Fin n), d < S.card →
      ∑ x : Fin n → Bool,
        (if f x then (1 : ℝ) else -1) * ∏ i ∈ S, (if x i then (-1 : ℝ) else 1) = 0

def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (d : ℕ),
    (∀ S : Finset (Fin n), d < S.card →
      ∑ x : Fin n → Bool,
        (if f x then (1 : ℝ) else -1) * ∏ i ∈ S, (if x i then (-1 : ℝ) else 1) = 0) →
    ∃ T : DTree n, (∀ x : Fin n → Bool, T.eval x = f x) ∧ T.depth ≤ C * d ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_decision_tree_vs_degree.main := by
  intro h1 h2
  rcases h2 with ⟨C, hC⟩
  exact ⟨C, fun n f d hdeg => hC n f d (h1 n f d hdeg)⟩

end OMA.R_decision_tree_vs_degree_R1
