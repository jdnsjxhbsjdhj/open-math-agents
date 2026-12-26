import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Universal First-Cube Poincaré Reduction for `k`-DNFs, `k`-CNFs, and `k`-Decision Lists (`R17`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across all `k`-DNFs,
`k`-CNFs, and `k`-Decision Lists:

* `H1` (**Unconditional First-Cube Poincaré FEI for 100% of All `k`-DNFs, `k`-CNFs, and
  `k`-Decision Lists**, proved unconditionally in `R17.H1`):
  for every `n : ℕ`, every `k : ℕ` with `1 ≤ k`, and every Boolean function
  `f : (Fin n → Bool) → Bool`:
  1. If `f` is a `k`-DNF (disjunction of terms of width `≤ k`), then
     `spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f`.
  2. If `f` is a `k`-CNF (conjunction of clauses of width `≤ k`), then
     `spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f`.
  3. If `f` is a `k`-Decision List (ordered list of rules `(term, val)` of width `≤ k` plus a
     default output `Bool`), then
     `spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f`.
* `H2` (**Complementary Non-1-Decision-List FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not computed by a
  `1`-Decision List satisfies `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` (specifically its `k`-Decision List bound specialized to `k = 1`, where
`1 + log₂ 1 + 6 = 7`) and `H2` (with constant `C`), setting `C_tot = max 7 C` and splitting
by whether `f` is computed by a `1`-Decision List closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R17

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional First-Cube Poincaré FEI for All `k`-DNFs, `k`-CNFs, and
`k`-Decision Lists, proved unconditionally in `R17.H1`)**: every `k`-DNF, `k`-CNF, and
`k`-Decision List (`k ≥ 1`) satisfies `spectralEntropy f ≤ (k + log₂ k + 6) · totalInfluence f`. -/
def H1 : Prop :=
  (∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
    (∃ (m : ℕ) (terms : Fin m → List (Fin n × Bool)),
      (∀ j, (terms j).length ≤ k) ∧
      ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ p ∈ terms j, x p.1 = p.2) →
    spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f) ∧
  (∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
    (∃ (m : ℕ) (clauses : Fin m → List (Fin n × Bool)),
      (∀ j, (clauses j).length ≤ k) ∧
      ∀ x : Fin n → Bool, f x = true ↔ ∀ j : Fin m, ∃ p ∈ clauses j, x p.1 = p.2) →
    spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f) ∧
  (∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
    (∃ (rules : List (List (Fin n × Bool) × Bool)) (d : Bool),
      (∀ r ∈ rules, r.1.length ≤ k) ∧
      ∀ x : Fin n → Bool,
        f x = rules.foldr
          (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) d) →
    spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f)

/-- **Hypothesis 2 (Complementary Non-1-Decision-List FEI)**:
there exists a universal constant `C` such that every Boolean function `f` not computed by a
`1`-Decision List satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (rules : List (List (Fin n × Bool) × Bool)) (d : Bool),
      (∀ r ∈ rules, r.1.length ≤ 1) ∧
      ∀ x : Fin n → Bool,
        f x = rules.foldr
          (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) d) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨_, _, h1_dl⟩ := h1
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 7 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (rules : List (List (Fin n × Bool) × Bool)) (d : Bool),
        (∀ r ∈ rules, r.1.length ≤ 1) ∧
        ∀ x : Fin n → Bool,
          f x = rules.foldr
            (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) d
  · have hbound := h1_dl n 1 f (le_refl 1) h
    have hlog1 : Real.logb 2 ((1 : ℕ) : ℝ) = 0 := by
      simp [Real.logb_one]
    rw [hlog1] at hbound
    have h7 : (((1 : ℕ) : ℝ) + 0 + 6) * totalInfluence f ≤ max 7 C * totalInfluence f := by
      have hle : (((1 : ℕ) : ℝ) + 0 + 6) ≤ max 7 C := by
        calc (((1 : ℕ) : ℝ) + 0 + 6) = 7 := by norm_num
          _ ≤ max 7 C := le_max_left 7 C
      exact mul_le_mul_of_nonneg_right hle hI_nn
    exact le_trans hbound h7
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 7 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R17
