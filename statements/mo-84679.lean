import Mathlib

/-!
# Costa's "Writing on Dirty Paper" (Dirty Paper Coding)

Source: https://mathoverflow.net/questions/84679
- Question body: Asks for introductions and mathematical background on M. Costa's (1983)
  "Writing on dirty paper" (*IEEE Trans. Information Theory* 29(3): 439–441), highlighting the
  main surprise: with interference known at the encoder, one can communicate at the exact same
  rate as if the channel ("paper") were completely clean.

Conventions & Scope:
- Part 1 (Costa's 1983 Gaussian Dirty Paper Coding Theorem):
  For signal power `P > 0`, interference power `Q > 0`, noise power `N > 0`, and inflation
  parameter `α : ℝ`, model the Gaussian channel `Y = X + S + Z` with auxiliary variable
  `U = X + α S` (`X ~ N(0, P)`, `S ~ N(0, Q)`, `Z ~ N(0, N)` independent).
  Define the covariance determinants `detUS`, `detUY`, the Gaussian mutual informations
  `mutualInfoUY`, `mutualInfoUS`, Costa's Gel'fand-Pinsker rate
  `costaRate P Q N α = mutualInfoUY P Q N α - mutualInfoUS P Q α`, and the clean-paper AWGN
  capacity `awgnCapacity P N = (1 / 2) * Real.log (1 + P / N)`.
  Prove:
  1. Exact determinant formulas `detUS = P * Q > 0` and
     `detUY = P * Q * (1 - α)² + N * (P + α² * Q) > 0`, giving Costa's closed form
     `costaRate P Q N α = (1 / 2) * Real.log (P * (P + Q + N) / (P * Q * (1 - α)² + N * (P + α² * Q)))`.
  2. Exact completing-the-square identity for the denominator around `α* = P / (P + N)`.
  3. **Costa's Dirty Paper Miracle**: `costaRate P Q N (P / (P + N)) = awgnCapacity P N`
     (completely independent of `Q`), and for all `α : ℝ`, `costaRate P Q N α ≤ awgnCapacity P N`,
     with equality iff `α = P / (P + N)`.
  4. Strict suboptimality of both naive strategies: treating interference as noise (`α = 0`,
     giving `(1/2) * log(1 + P / (Q + N)) < awgnCapacity P N`) and full pre-subtraction (`α = 1`,
     giving `(1/2) * log(P * (P + Q + N) / (N * (P + Q))) < awgnCapacity P N`, which even
     becomes strictly negative whenever `P < N` and `Q > P² / (N - P)`).
- Part 2 (Kuznetsov-Tsybakov / Linear-Coset Zero-Error Dirty Paper Coding over `𝔽₂^n`):
  For a linear parity-check / syndrome decoder `M : Matrix (Fin k) (Fin n) (ZMod 2)` and a set
  of stuck/dirty positions `D : Finset (Fin n)`:
  1. **Exact Dual-Support Characterization**: Every message `m : Fin k → ZMod 2` can be written
     to agree with every dirt pattern `s` on `D` (with exact zero-error decoding `M *ᵥ y = m`,
     without the decoder knowing `D` or `s`) **if and only if** no nonzero vector in the row
     space of `M` is supported inside `D` (`∀ v, (∀ i, i ∉ D → M.vecMul v i = 0) → v = 0`).
  2. **Explicit Optimal 1-Defect Dirty Paper Code**: For every `n ≥ 1`, the `(n - 1) × n`
     parity-difference matrix `parityCheck1 n` achieves rate `n - 1` bits on `n`-bit paper with
     any single dirty bit at any position `i₀` and any stuck value `b`, with a **unique** valid
     codeword `y` for every message `m`.
- Part 3 (1D Lattice / Modulo-`Δ` Dirty Paper Precoding):
  For `Δ > 0`, define `centeredMod Δ t := t - Δ * ⌊t / Δ + 1 / 2⌋`.
  Prove that for every message `m ∈ [-Δ/2, Δ/2)` and every real interference `s : ℝ`,
  the precoded transmit signal `x = centeredMod Δ (m - s)` satisfies bounded amplitude
  `-Δ/2 ≤ x ∧ x < Δ/2` (hence `|x| ≤ Δ/2`, independent of `s`) and exact zero-error modulo
  recovery `centeredMod Δ (x + s) = m`.
- Not formalized: multi-letter random-coding error-exponent achievability and converse proofs
  for the Gel'fand-Pinsker coding theorem.
-/

namespace OMA.S_mo_84679

/-- Covariance determinant `det Σ_{U, S}` for `U = X + α S`. -/
def detUS (P Q α : ℝ) : ℝ := (P + α ^ 2 * Q) * Q - (α * Q) ^ 2

/-- Covariance determinant `det Σ_{U, Y}` for `U = X + α S` and `Y = X + S + Z`. -/
def detUY (P Q N α : ℝ) : ℝ := (P + α ^ 2 * Q) * (P + Q + N) - (P + α * Q) ^ 2

/-- Gaussian mutual information `I(U; Y)`. -/
noncomputable def mutualInfoUY (P Q N α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((P + α ^ 2 * Q) * (P + Q + N) / detUY P Q N α)

/-- Gaussian mutual information `I(U; S)`. -/
noncomputable def mutualInfoUS (P Q α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((P + α ^ 2 * Q) * Q / detUS P Q α)

/-- Costa's Gel'fand-Pinsker rate `R(α) = I(U; Y) - I(U; S)`. -/
noncomputable def costaRate (P Q N α : ℝ) : ℝ :=
  mutualInfoUY P Q N α - mutualInfoUS P Q α

/-- Clean-paper AWGN channel capacity `C = (1/2) log(1 + P / N)`. -/
noncomputable def awgnCapacity (P N : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P / N)

/-- Exact zero-error writability of linear decoder `M` against dirty coordinate set `D`. -/
def IsDirtyPaperWritable {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (D : Finset (Fin n)) : Prop :=
  ∀ (s : Fin n → ZMod 2) (m : Fin k → ZMod 2),
    ∃ y : Fin n → ZMod 2, (∀ i ∈ D, y i = s i) ∧ M.mulVec y = m

/-- Explicit `k × (k + 1)` syndrome matrix `(M y)_r = y_r + y_k` tolerating any 1 dirty bit. -/
def parityCheck1 (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) (ZMod 2) :=
  Matrix.of fun r j => if j = r.castSucc ∨ j = Fin.last k then 1 else 0

/-- Centered modulo-`Δ` lattice reduction into `[-Δ/2, Δ/2)`. -/
noncomputable def centeredMod (Δ t : ℝ) : ℝ :=
  t - Δ * (⌊t / Δ + 1 / 2⌋ : ℝ)

/-- Main theorem establishing Costa's 1983 Gaussian Dirty Paper Coding theorem, the exact
linear-coset / Kuznetsov-Tsybakov dual-support criterion and optimal 1-defect code over `𝔽₂^n`,
and 1D modulo-`Δ` lattice precoding. -/
theorem main :
    (∀ (P Q N : ℝ), 0 < P → 0 < Q → 0 < N →
      (∀ α : ℝ,
        detUS P Q α = P * Q ∧
        detUY P Q N α = P * Q * (1 - α) ^ 2 + N * (P + α ^ 2 * Q) ∧
        detUY P Q N α =
          Q * (P + N) * (α - P / (P + N)) ^ 2 + P * N * (P + Q + N) / (P + N) ∧
        costaRate P Q N α =
          (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / detUY P Q N α)) ∧
      costaRate P Q N (P / (P + N)) = awgnCapacity P N ∧
      (∀ α : ℝ, costaRate P Q N α ≤ awgnCapacity P N) ∧
      (∀ α : ℝ, costaRate P Q N α = awgnCapacity P N ↔ α = P / (P + N)) ∧
      (costaRate P Q N 0 = (1 / 2 : ℝ) * Real.log (1 + P / (Q + N)) ∧
       costaRate P Q N 0 < awgnCapacity P N) ∧
      (costaRate P Q N 1 = (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / (N * (P + Q))) ∧
       costaRate P Q N 1 < awgnCapacity P N ∧
       (P < N → P ^ 2 / (N - P) < Q → costaRate P Q N 1 < 0))) ∧
    ((∀ (k n : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2)) (D : Finset (Fin n)),
        IsDirtyPaperWritable M D ↔
          ∀ v : Fin k → ZMod 2, (∀ i : Fin n, i ∉ D → M.vecMul v i = 0) → v = 0) ∧
      (∀ (k : ℕ) (i₀ : Fin (k + 1)) (b : ZMod 2) (m : Fin k → ZMod 2),
        ∃! y : Fin (k + 1) → ZMod 2, y i₀ = b ∧ (parityCheck1 k).mulVec y = m)) ∧
    (∀ (Δ : ℝ), 0 < Δ →
      ∀ (m s : ℝ), -(Δ / 2) ≤ m → m < Δ / 2 →
        let x := centeredMod Δ (m - s);
        -(Δ / 2) ≤ x ∧ x < Δ / 2 ∧ |x| ≤ Δ / 2 ∧ centeredMod Δ (x + s) = m) := by
  sorry

end OMA.S_mo_84679
