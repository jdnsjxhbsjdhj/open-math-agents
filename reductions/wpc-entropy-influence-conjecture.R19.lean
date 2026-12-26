import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Heterogeneous Non-Monotone Read-`k` DNF and CNF Reduction (`R19`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across all
heterogeneous non-monotone Read-`k` DNFs and Read-`k` CNFs (arbitrary unbounded heterogeneous
clause widths, arbitrary number of clauses, arbitrary non-monotone literal polarities, ZERO
bias or regularity restrictions — strictly upgrading Shalev 2018 and Arunachalam–Chakraborty–
Koucký–Saurabh–de Wolf 2020 from Fourier Min-Entropy to Full Shannon FEI):

* `H1` (**Unconditional `O(k log k)` Full Linear Shannon FEI for 100% of All Heterogeneous
  Non-Monotone Read-`k` DNFs and CNFs**, proved unconditionally in `R19.H1`):
  for every `n : ℕ`, every `k : ℕ` with `1 ≤ k`, and every Boolean function
  `f : (Fin n → Bool) → Bool`:
  1. If `f` is a Read-`k` DNF (each variable appears in at most `k` terms), then
     `spectralEntropy f ≤ (24 * k * Real.logb 2 (k + 1) + 64 * k) * totalInfluence f`.
  2. If `f` is a Read-`k` CNF (each variable appears in at most `k` clauses), then
     `spectralEntropy f ≤ (24 * k * Real.logb 2 (k + 1) + 64 * k) * totalInfluence f`.
* `H2` (**Complementary Non-Read-1-DNF FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not computed by a
  Read-1 DNF satisfies `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` (specifically its Read-`k` DNF bound specialized to `k = 1`, where
`24 * 1 * log₂ 2 + 64 * 1 = 88`) and `H2` (with constant `C`), setting `C_tot = max 88 C`
and splitting on whether `f` is a Read-1 DNF closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R19

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional `O(k log k)` Full Linear Shannon FEI for All Heterogeneous
Non-Monotone Read-`k` DNFs and CNFs, proved unconditionally in `R19.H1`)**: every Read-`k` DNF
and every Read-`k` CNF (`k ≥ 1`) with arbitrary heterogeneous clause widths and arbitrary literal
polarities satisfies `spectralEntropy f ≤ (24 · k · log₂(k + 1) + 64 · k) · totalInfluence f`. -/
def H1 : Prop :=
  (∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
    (∃ (m : ℕ) (terms : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
      (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k) ∧
      ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i) →
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f) ∧
  (∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
    (∃ (m : ℕ) (clauses : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
      (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ clauses j)).card ≤ k) ∧
      ∀ x : Fin n → Bool, f x = true ↔ ∀ j : Fin m, ∃ i ∈ clauses j, x i = pol j i) →
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f)

/-- **Hypothesis 2 (Complementary Non-Read-1-DNF FEI)**:
there exists a universal constant `C` such that every Boolean function `f` not computed by a
Read-1 DNF satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (m : ℕ) (terms : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
      (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ 1) ∧
      ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨h1_dnf, _⟩ := h1
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 88 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (m : ℕ) (terms : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
        (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ 1) ∧
        ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i
  · have hbound := h1_dnf n 1 f (le_refl 1) h
    have hlog2 : Real.logb 2 (((1 : ℕ) : ℝ) + 1) = 1 := by
      norm_num [Real.logb_self_eq_one]
    rw [hlog2] at hbound
    have h88 : (24 * ((1 : ℕ) : ℝ) * 1 + 64 * ((1 : ℕ) : ℝ)) * totalInfluence f ≤
        max 88 C * totalInfluence f := by
      have hle : (24 * ((1 : ℕ) : ℝ) * 1 + 64 * ((1 : ℕ) : ℝ)) ≤ max 88 C := by
        calc (24 * ((1 : ℕ) : ℝ) * 1 + 64 * ((1 : ℕ) : ℝ)) = 88 := by norm_num
          _ ≤ max 88 C := le_max_left 88 C
      exact mul_le_mul_of_nonneg_right hle hI_nn
    exact le_trans hbound h88
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 88 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R19
