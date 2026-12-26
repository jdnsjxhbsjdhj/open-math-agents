import OMAStatements.S_ltf_degree1_weight_bks

/-
Reduction of the Benjamini-Kalai-Schramm LTF degree-1 Fourier weight conjecture
(`ltf-degree1-weight-bks`) to generic, strictly positive-weight, nonnegative-bias LTFs:
- `H1`: Every linear threshold function `(w, b)` on `n` bits has the same degree-1 Fourier
  weight as some LTF `(w', b')` with `0 ≤ b'`, `∀ i, 0 < w' i`, and strict separation
  `∀ x, b' + ∑ i, w' i * sign (x i) ≠ 0`.
- `H2`: The BKS `2 / π` lower bound restricted to such canonical generic positive-weight LTFs.
-/

namespace OMA.R_ltf_degree1_weight_bks_R1

open OMA.S_ltf_degree1_weight_bks

def H1 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (b : ℝ),
    ∃ (w' : Fin n → ℝ) (b' : ℝ),
      0 ≤ b' ∧ (∀ i : Fin n, 0 < w' i) ∧
      (∀ x : Bits n, b' + ∑ i : Fin n, w' i * sign (x i) ≠ 0) ∧
      (∑ x : Bits n, out w' b' x) ^ 2 +
        ∑ i : Fin n, (∑ x : Bits n, out w' b' x * sign (x i)) ^ 2 =
      (∑ x : Bits n, out w b x) ^ 2 +
        ∑ i : Fin n, (∑ x : Bits n, out w b x * sign (x i)) ^ 2

def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (b : ℝ),
    0 ≤ b → (∀ i : Fin n, 0 < w i) →
    (∀ x : Bits n, b + ∑ i : Fin n, w i * sign (x i) ≠ 0) →
    (2 / Real.pi) * ((2 : ℝ) ^ n) ^ 2 ≤
      (∑ x : Bits n, out w b x) ^ 2 +
        ∑ i : Fin n, (∑ x : Bits n, out w b x * sign (x i)) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_ltf_degree1_weight_bks.main := by
  intro h1 h2 n w b
  rcases h1 n w b with ⟨w', b', hb', hw', hsep, heq⟩
  rw [← heq]
  exact h2 n w' b' hb' hw' hsep

end OMA.R_ltf_degree1_weight_bks_R1
