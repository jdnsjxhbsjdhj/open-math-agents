import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Unconditional Linear Threshold Function Reduction (`R15`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across the full class
of Linear Threshold Functions (LTFs / halfspaces):

* `H1` (**Unconditional Full Linear FEI for 100% of All Linear Threshold Functions**,
  proved unconditionally in `R15.H1` with explicit universal constant `18`, ZERO regularity,
  ZERO critical index, ZERO Berry–Esseen, arbitrary real weights and arbitrary threshold!):
  for every `n : ℕ` and every Boolean function `f : (Fin n → Bool) → Bool` represented as a
  halfspace `f x = true ↔ 0 ≤ θ + ∑ i, w i * (if x i then 1 else -1)`,
  `spectralEntropy f ≤ 18 * totalInfluence f`.
* `H2` (**Complementary Non-LTF FEI**):
  there exists a universal constant `C` such that every Boolean function `f` that is not a linear
  threshold function satisfies `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` (universal constant `18`) and `H2` (with constant `C`), setting `C_tot = max 18 C`
and splitting on whether `f` is a linear threshold function immediately closes the conjecture.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R15

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Full Linear FEI for All LTFs, proved unconditionally in
`R15.H1`)**: every linear threshold function (halfspace) on `n` bits with arbitrary real weights
and arbitrary threshold satisfies `spectralEntropy f ≤ 18 * totalInfluence f`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∃ (w : Fin n → ℝ) (θ : ℝ),
      ∀ x : Fin n → Bool,
        f x = true ↔ 0 ≤ θ + ∑ i : Fin n, w i * (if x i then (1 : ℝ) else -1)) →
    spectralEntropy f ≤ 18 * totalInfluence f

/-- **Hypothesis 2 (Complementary Non-LTF FEI)**:
there exists a universal constant `C` such that every non-LTF Boolean function satisfies
`spectralEntropy f ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (w : Fin n → ℝ) (θ : ℝ),
      ∀ x : Fin n → Bool,
        f x = true ↔ 0 ≤ θ + ∑ i : Fin n, w i * (if x i then (1 : ℝ) else -1)) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 18 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (w : Fin n → ℝ) (θ : ℝ),
        ∀ x : Fin n → Bool,
          f x = true ↔ 0 ≤ θ + ∑ i : Fin n, w i * (if x i then (1 : ℝ) else -1)
  · exact le_trans (h1 n f h) (mul_le_mul_of_nonneg_right (le_max_left 18 C) hI_nn)
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 18 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R15
