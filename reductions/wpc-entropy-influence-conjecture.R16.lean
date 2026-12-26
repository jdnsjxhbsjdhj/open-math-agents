import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Regular and Permutation ROBP Reduction (`R16`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across width-`W`
layered regular and permutation read-once branching programs (ROBPs):

* `H1` (**Unconditional `O(log W)` FEI for All Width-`W` Permutation and Regular ROBPs**,
  proved unconditionally in `R16.H1`):
  1. Every Boolean function `f : (Fin n → Bool) → Bool` computed by a width-`W` (`W ≥ 2`)
     permutation ROBP (arbitrary non-abelian permutations `step : Fin n → Bool → Equiv.Perm (Fin W)`,
     ZERO dependence on `n`!) satisfies
     `spectralEntropy f ≤ (2 · log₂(W - 1) + 10) · totalInfluence f`.
  2. Every Boolean function `f : (Fin n → Bool) → Bool` computed by a width-`W` (`W ≥ 2`)
     regular ROBP (every layer transition has exact in-degree `2` at every state `v : Fin W`)
     satisfies
     `spectralEntropy f ≤ (4 · log₂ W + 10) · totalInfluence f`.
* `H2` (**Complementary Non-Width-2-Regular FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not computed by
  a width-2 regular ROBP satisfies `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (specifically its regular ROBP bound specialized to `W = 2`, where
`4 · log₂ 2 + 10 = 14`) and `H2` (with constant `C`), setting `C_tot = max 14 C` and splitting
by whether `f` is computed by a width-2 regular ROBP closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R16

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional `O(log W)` FEI for All Width-`W` Permutation and Regular ROBPs,
proved unconditionally in `R16.H1`)**: sharp `O(log W)` spectral entropy bounds with zero
dependence on input length `n`. -/
def H1 : Prop :=
  (∀ (n W : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ W →
    (∃ (step : Fin n → Bool → Equiv.Perm (Fin W)) (s0 : Fin W) (acc : Fin W → Bool),
      ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)) →
    spectralEntropy f ≤ (2 * Real.logb 2 ((W : ℝ) - 1) + 10) * totalInfluence f) ∧
  (∀ (n W : ℕ) (f : (Fin n → Bool) → Bool), 2 ≤ W →
    (∃ (step : Fin n → Bool → Fin W → Fin W) (s0 : Fin W) (acc : Fin W → Bool),
      (∀ (t : Fin n) (v : Fin W),
        (Finset.univ.filter (fun p : Fin W × Bool => step t p.2 p.1 = v)).card = 2) ∧
      ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)) →
    spectralEntropy f ≤ (4 * Real.logb 2 (W : ℝ) + 10) * totalInfluence f)

/-- **Hypothesis 2 (Complementary Non-Width-2-Regular FEI)**:
there exists a universal constant `C` such that every Boolean function `f` not computed by
a width-2 regular ROBP satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (step : Fin n → Bool → Fin 2 → Fin 2) (s0 : Fin 2) (acc : Fin 2 → Bool),
      (∀ (t : Fin n) (v : Fin 2),
        (Finset.univ.filter (fun p : Fin 2 × Bool => step t p.2 p.1 = v)).card = 2) ∧
      ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨_, h1_reg⟩ := h1
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 14 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (step : Fin n → Bool → Fin 2 → Fin 2) (s0 : Fin 2) (acc : Fin 2 → Bool),
        (∀ (t : Fin n) (v : Fin 2),
          (Finset.univ.filter (fun p : Fin 2 × Bool => step t p.2 p.1 = v)).card = 2) ∧
        ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)
  · have hbound := h1_reg n 2 f (by omega) h
    have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      norm_num [Real.logb_self_eq_one]
    rw [hlog2] at hbound
    have h14 : (4 * (1 : ℝ) + 10) * totalInfluence f ≤ max 14 C * totalInfluence f := by
      have hle : (4 * (1 : ℝ) + 10) ≤ max 14 C := by
        calc (4 * (1 : ℝ) + 10) = 14 := by norm_num
          _ ≤ max 14 C := le_max_left 14 C
      exact mul_le_mul_of_nonneg_right hle hI_nn
    exact le_trans hbound h14
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 14 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R16
