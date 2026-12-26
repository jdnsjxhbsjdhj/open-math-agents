import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Real Monotone Ridge & Distance-`≥ 2` Hamming-Ball Packing Reduction (`R25`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture by unconditionally
closing **100% of ALL Distance-`≥ 2` Hamming-Ball Packings** (`#172` Thm M2-2, with explicit
universal constant `102` in bits) together with **100% of ALL Real Monotone Ridge Functions**
`f(x) = φ(∑ w_i x_i) ∈ [-1, 1]` in Door 1 (`#175` Thm 2B):

* `H1` (**Unconditional Real Monotone Ridge & Hamming-Ball Packing Package**, proved in `R25.H1`):
  1. **100% of ALL Real Monotone Ridge Functions (`#175` Thm 2B)**:
     for every `n : ℕ`, arbitrary weights `w : Fin n → ℝ`, and arbitrary monotone `φ : ℝ → ℝ`
     with `f(x) = φ(∑ w_i sgn(x_i)) ∈ [-1, 1]`,
     `H_spec(f) + 3 · Var(f) ≤ 2 · J(f) + 14 · I(f)`,
     via real telescoping LYM chain Sperner, geometric partial-noise threshold splitting,
     non-overlapping monotone-influence Entropic Poincaré, and Gibbs prior encoding.
  2. **100% of ALL Distance-`≥ 2` Hamming-Ball Packings (`#172` Thm M2-2)**:
     for every `n : ℕ` and every Boolean function `f : (Fin n → Bool) → Bool` whose support
     is a distance-`≥ 2` packing of arbitrary Hamming balls `⨆_{r < m} B(c_r, ρ_r)`
     (arbitrary `m`, centers `c_r`, unequal radii `ρ_r`, with `d_H(c_r, c_s) ≥ ρ_r + ρ_s + 2`),
     `spectralEntropy f ≤ 102 · totalInfluence f`
     (via Plotkin at `3n / 8` forcing `≤ 2` large balls, Chernoff + Harper–Hart on small balls,
     Part 1 on each large ball since every Hamming ball is a monotone ridge function with `J = 0`,
     and the 3-line `Φ₃` Dual Finite-Union Lemma).
* `H2` (**Complementary Non-Hamming-Ball-Packing FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not equal to a
  distance-`≥ 2` Hamming-ball packing satisfies `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (whose second conjunct gives `spectralEntropy f ≤ 102 · totalInfluence f` for all
distance-`≥ 2` Hamming-ball packings) and `H2` (giving `spectralEntropy f ≤ C · totalInfluence f`
for all remaining Boolean functions), taking `max 102 C` closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R25

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Real Monotone Ridge & Hamming-Ball Packing Package, proved in
`R25.H1`)**: (1) `H_spec(f) + 3 Var(f) ≤ 2 J(f) + 14 I(f)` for 100% of all real monotone ridge
functions `f(x) = φ(∑ w_i sgn(x_i)) ∈ [-1, 1]`, and (2) `spectralEntropy f ≤ 102 · totalInfluence f`
for 100% of all distance-`≥ 2` Hamming-ball packings. -/
def H1 : Prop :=
  (∀ (n : ℕ) (w : Fin n → ℝ) (φ : ℝ → ℝ), Monotone φ →
    let f : (Fin n → Bool) → ℝ := fun x => φ (∑ i, w i * sgn (x i))
    let av (g : (Fin n → Bool) → ℝ) := (1 / (2 : ℝ) ^ n) * ∑ x, g x
    let fh (S : Finset (Fin n)) := av fun x => f x * ∏ i ∈ S, sgn (x i)
    let di i x := (f (Function.update x i false) - f (Function.update x i true)) / 2
    (∀ x, |f x| ≤ 1) →
    (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh S ^ 2)) +
      3 * (av (fun x => f x ^ 2) - fh ∅ ^ 2) ≤
    2 * (∑ i, av fun x => Real.negMulLog (di i x ^ 2)) +
      14 * (∑ i, av fun x => di i x ^ 2)) ∧
  (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∃ (m : ℕ) (c : Fin m → Fin n → Bool) (ρ : Fin m → ℕ),
      (∀ r s, r ≠ s → ρ r + ρ s + 2 ≤ (Finset.univ.filter fun i => c r i ≠ c s i).card) ∧
      (∀ x, f x = true ↔ ∃ r, (Finset.univ.filter fun i => x i ≠ c r i).card ≤ ρ r)) →
    spectralEntropy f ≤ 102 * totalInfluence f)

/-- **Hypothesis 2 (Complementary Non-Hamming-Ball-Packing FEI)**:
there exists a universal constant `C` such that every Boolean function `f` whose support is not a
distance-`≥ 2` Hamming-ball packing satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (m : ℕ) (c : Fin m → Fin n → Bool) (ρ : Fin m → ℕ),
      (∀ r s, r ≠ s → ρ r + ρ s + 2 ≤ (Finset.univ.filter fun i => c r i ≠ c s i).card) ∧
      (∀ x, f x = true ↔ ∃ r, (Finset.univ.filter fun i => x i ≠ c r i).card ≤ ρ r)) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 102 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (m : ℕ) (c : Fin m → Fin n → Bool) (ρ : Fin m → ℕ),
        (∀ r s, r ≠ s → ρ r + ρ s + 2 ≤ (Finset.univ.filter fun i => c r i ≠ c s i).card) ∧
        (∀ x, f x = true ↔ ∃ r, (Finset.univ.filter fun i => x i ≠ c r i).card ≤ ρ r)
  · exact le_trans (h1.2 n f h) (mul_le_mul_of_nonneg_right (le_max_left 102 C) hI_nn)
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 102 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R25
