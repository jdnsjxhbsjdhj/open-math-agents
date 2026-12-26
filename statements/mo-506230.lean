import Mathlib

/-!
# Program length, entropy and extracted work, for classical and quantum memories

Source: https://mathoverflow.net/questions/506230

The post asks (1) for mathematical connections between Kolmogorov complexity, information entropy and the work extracted by a
heat engine, in the classical and in the quantum context, and (2) what breaks in the entropic uncertainty relation and in the
theory of work extraction if one assumes compressibility beyond Kolmogorov complexity.

Conventions. A machine is a partial map from binary programs to outputs whose domain is prefix-free and which has every output.
`K U x` is the length of a shortest program for `x`, so for the universal prefix-free machine it is the Kolmogorov complexity.
`H` is the entropy in nats. The engine of Bennett and Zurek replaces a tape of `n` bits with content `x` by a shortest program
for `x` and `n - K U x` blank bits, and a Szilard engine converts each blank bit into the work `τ * log 2`, where `τ` is
Boltzmann's constant times the temperature. So `work τ n U x p` is the mean work extracted when the content is `x i` with
probability `p i`. The second law bounds the mean work by the free energy difference `τ * (n * log 2 - H p)`.

A quantum state (density matrix) is given by its spectral decomposition: an orthonormal basis `ψ` and the eigenvalues `w`.
Then `H w` is the von Neumann entropy and `prob w ψ e i` is the probability of the outcome `i` of a measurement in the
orthonormal basis `e`.
-/

namespace OMA.S_mo_506230

/-- A prefix-free machine with outputs in `α`. -/
structure Machine (α : Type) where
  run : List Bool → Option α
  prefixFree : ∀ u v, run u ≠ none → run v ≠ none → u <+: v → u = v
  total : ∀ x, ∃ u, run u = some x

/-- Length of a shortest program for `x`. -/
noncomputable def K {α : Type} (U : Machine α) (x : α) : ℕ := sInf {n | ∃ u, U.run u = some x ∧ u.length = n}

/-- Probability distributions. -/
def IsDist {ι : Type} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Entropy, in nats. -/
noncomputable def H {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- Mean length of the shortest program for the random object `x i`. -/
noncomputable def meanK {α ι : Type} [Fintype ι] (U : Machine α) (x : ι → α) (p : ι → ℝ) : ℝ := ∑ i, p i * (K U (x i) : ℝ)

/-- Mean work extracted from a tape of `n` bits by compression followed by a Szilard engine. -/
noncomputable def work {α ι : Type} [Fintype ι] (τ : ℝ) (n : ℕ) (U : Machine α) (x : ι → α) (p : ι → ℝ) : ℝ :=
  ∑ i, p i * (τ * Real.log 2 * ((n : ℝ) - (K U (x i) : ℝ)))

/-- Outcome probabilities of a measurement in the basis `e`, for the state with eigenvectors `ψ` and eigenvalues `w`. -/
noncomputable def prob {ι : Type} [Fintype ι] (w : ι → ℝ) (ψ e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i : ι) : ℝ :=
  ∑ k, w k * ‖inner ℂ (e i) (ψ k)‖ ^ 2

theorem main :
    -- entropy bounds the mean program length, and the mean work obeys the second law, for every machine
    (∀ (α ι : Type) [Fintype ι] (U : Machine α) (x : ι → α) (p : ι → ℝ), Function.Injective x → IsDist p →
      H p ≤ Real.log 2 * meanK U x p ∧
      ∀ (τ : ℝ) (n : ℕ), 0 ≤ τ → work τ n U x p ≤ τ * (n * Real.log 2 - H p)) ∧
    -- both bounds are attained up to one bit
    (∀ (ι : Type) [Fintype ι] (p : ι → ℝ), IsDist p → (∀ i, 0 < p i) → ∃ U : Machine ι,
      Real.log 2 * meanK U id p < H p + Real.log 2 ∧
      ∀ (τ : ℝ) (n : ℕ), 0 < τ → τ * (n * Real.log 2 - H p) - τ * Real.log 2 < work τ n U id p) ∧
    -- compression beyond the entropy: Kraft's inequality fails, no machine does it, and the second law would be violated
    (∀ (ι : Type) [Fintype ι] (p : ι → ℝ) (L : ι → ℕ), IsDist p → Real.log 2 * ∑ i, p i * (L i : ℝ) < H p →
      1 < ∑ i, (1 / 2 : ℝ) ^ L i ∧
      (∀ (α : Type) (U : Machine α) (x : ι → α), Function.Injective x → ¬ ∀ i, K U (x i) ≤ L i) ∧
      ∀ (τ : ℝ) (n : ℕ), 0 < τ → τ * (n * Real.log 2 - H p) < ∑ i, p i * (τ * Real.log 2 * ((n : ℝ) - (L i : ℝ)))) ∧
    -- quantum memories
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (ψ e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (c : ℝ), IsDist w → 0 < c →
      (∀ i j, ‖inner ℂ (f j) (e i)‖ ≤ c) →
      -- a measurement gives at least the von Neumann entropy, with equality in the eigenbasis
      IsDist (prob w ψ e) ∧ H w ≤ H (prob w ψ e) ∧ H (prob w ψ ψ) = H w ∧
      -- the entropic uncertainty relation of Maassen and Uffink
      -2 * Real.log c ≤ H (prob w ψ e) + H (prob w ψ f) ∧
      ∀ (α β : Type) (U : Machine α) (V : Machine β) (x : ι → α) (y : ι → β), Function.Injective x → Function.Injective y →
        -- the same for program lengths
        -2 * Real.log c ≤ Real.log 2 * (meanK U x (prob w ψ e) + meanK V y (prob w ψ f)) ∧
        -- work from the record of one measurement, and from the records of two measurements on two copies
        (∀ (τ : ℝ) (n : ℕ), 0 ≤ τ → work τ n U x (prob w ψ e) ≤ τ * (n * Real.log 2 - H w) ∧
          work τ n U x (prob w ψ e) + work τ n V y (prob w ψ f) ≤ τ * (2 * (n * Real.log 2) + 2 * Real.log c)) ∧
        -- code lengths which violate the uncertainty relation are not realised by any machines
        ∀ L M : ι → ℕ, Real.log 2 * (∑ i, prob w ψ e i * (L i : ℝ) + ∑ i, prob w ψ f i * (M i : ℝ)) < -2 * Real.log c →
          ¬ ((∀ i, K U (x i) ≤ L i) ∧ ∀ i, K V (y i) ≤ M i)) := by
  sorry

end OMA.S_mo_506230
