import Mathlib

/- Real interpolation between a space and one of its approximation spaces, by approximation theory alone. V n is any increasing family of nonempty sets (subspaces, or n term sets at dyadic scales), E is the error of best approximation, N is the approximation space seminorm with smoothness s and fine index q, and K is the K functional at dyadic points. The K functional has a two sided formula in the errors, and the dyadic interpolation seminorm with parameters theta, r is equivalent to the approximation space seminorm with smoothness theta s and fine index r. Constants depend only on s, q, theta, r. -/
namespace OMA.S_mo_178873

open scoped ENNReal NNReal

variable {X : Type} [PseudoEMetricSpace X]

noncomputable def E (V : ℕ → Set X) (n : ℕ) (f : X) : ℝ≥0∞ := ⨅ v ∈ V n, edist f v

noncomputable def w (a : ℝ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ a

noncomputable def N (V : ℕ → Set X) (s q : ℝ) (g : X) : ℝ≥0∞ :=
  (∑' n : ℕ, (w (n * s) * E V n g) ^ q) ^ (1 / q)

noncomputable def K (V : ℕ → Set X) (s q : ℝ) (f : X) (m : ℕ) : ℝ≥0∞ :=
  ⨅ g : X, edist f g + w (-(m * s)) * N V s q g

noncomputable def head (V : ℕ → Set X) (s q : ℝ) (f : X) (m : ℕ) : ℝ≥0∞ :=
  (∑ n ∈ Finset.range m, (w (n * s) * E V n f) ^ q) ^ (1 / q)

theorem main : ∀ s q θ r : ℝ, 0 < s → 0 < q → 0 < θ → θ < 1 → 0 < r →
    ∃ C : ℝ≥0, ∀ (X : Type) [PseudoEMetricSpace X] (V : ℕ → Set X),
      Monotone V → (∀ n, (V n).Nonempty) → ∀ f : X,
        (∀ m, E V m f ≤ K V s q f m ∧
          w (-(m * s)) * head V s q f m ≤ C * K V s q f m ∧
          K V s q f m ≤ C * (E V m f + w (-(m * s)) * head V s q f m)) ∧
        (∑' m : ℕ, (w (m * (θ * s)) * E V m f) ^ r) ≤
          (∑' m : ℕ, (w (m * (θ * s)) * K V s q f m) ^ r) ∧
        (∑' m : ℕ, (w (m * (θ * s)) * K V s q f m) ^ r) ≤
          C * (∑' m : ℕ, (w (m * (θ * s)) * E V m f) ^ r) := by
  sorry

end OMA.S_mo_178873
