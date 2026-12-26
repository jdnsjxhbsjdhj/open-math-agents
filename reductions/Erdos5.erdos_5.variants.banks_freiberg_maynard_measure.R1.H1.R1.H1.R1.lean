import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094.
-- Credit: @bigdegenenergy

/-!
The step is Theorem 4.3 (i) of the paper with m = 1. The paper proves it from two inputs, and
this file separates them.

* `H1` is the analytic input: Lemma 4.1 (zero free region for smooth moduli, from Chang's bound)
  together with Theorem 4.2 (the modified Bombieri-Vinogradov theorem). For every large `N` there
  is an exceptional prime `Z` (or `Z = 1`), with `Z` at least a constant times `log log N` by (4.7),
  such that Bombieri-Vinogradov holds for the moduli `q < N ^ (1/2 - δ)` that are multiples of a
  smooth squarefree `q₀ < N ^ ε` and coprime to `Z`, with the saving `N / (φ(q₀) (log N) ^ C)`.
  The estimate is stated for every `x ∈ [N, 3N]`, the range in which the sieve meets primes
  `n + hᵢ` with `n ∈ (N, 2N]` and `hᵢ ≤ N`.
* `H2` is the sieve input: the Maynard-Tao sieve of Section 4.2 (Lemmas 4.4-4.6 and the
  deduction of Theorem 4.3), conditional on the estimate of `H1` for the given `Z`. Its proof uses
  `Z` only through this estimate and through `Z / φ(Z) → 1`, which follows from the size bound.

`main` takes `Z` from `H1` with the parameter `2 ε` (the paper uses `Z_{N^{4ε}}` and the modulus
`W < N ^ (2ε)` in Theorem 4.3) and feeds it to `H2`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1

/-- BFM Lemma 4.1 + Theorem 4.2: an exceptional prime `Z` (or `Z = 1`), of size at least
`c log log N`, outside whose multiples Bombieri-Vinogradov holds for smooth multiples. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              ∃ M : ℕ → ℝ,
                (∀ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
                  ∀ a : ℕ, Nat.Coprime a q →
                    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
                        ArithmeticFunction.vonMangoldt n) -
                      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
                      ≤ M q) ∧
                (∑ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z), M q) ≤
                  K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

/-- BFM Section 4.2: the Maynard-Tao sieve (Theorem 4.3 (i), m = 1) for any `Z` of size at least
`c log log N` that satisfies the modified Bombieri-Vinogradov estimate with modulus bound
`N ^ (2ε)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 144 ∣ k →
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ K : ℝ,
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) →
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ (2 * ε) →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ ((2 * ε) / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              ∃ M : ℕ → ℝ,
                (∀ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
                  ∀ a : ℕ, Nat.Coprime a q →
                    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
                        ArithmeticFunction.vonMangoldt n) -
                      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
                      ≤ M q) ∧
                (∑ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z), M q) ≤
                  K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C)) →
          ∀ (h : Fin k → ℕ) (col : Fin k → Fin 9) (b : ℕ),
            Function.Injective h → (∀ i, h i ≤ N) →
            (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
            (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) →
              (p : ℝ) ≤ ε * log (N : ℝ)) →
            (∀ a : Fin 9, 9 * (Finset.univ.filter fun i => col i = a).card = k) →
            (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
            ∃ n : ℕ, N < n ∧ n ≤ 2 * N ∧
              (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p]) ∧
              ∃ i j, col i ≠ col j ∧ (n + h i).Prime ∧ (n + h j).Prime

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1.H1 := by
  rintro ⟨c, hc, h1⟩ h2
  obtain ⟨k₀, hk⟩ := h2 c hc
  refine ⟨c, hc, k₀, fun k hk0 hk144 => ?_⟩
  obtain ⟨δ, C, hδ0, hδ1, hC, ε₀, hε₀, hs⟩ := hk k hk0 hk144
  obtain ⟨ε₁, hε₁, hb⟩ := h1 δ hδ0 hδ1 C hC
  refine ⟨min ε₀ (ε₁ / 2), lt_min hε₀ (half_pos hε₁), fun ε hε hεlt => ?_⟩
  have hεa : ε < ε₀ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεb : ε < ε₁ / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨K, N₁, hN₁⟩ := hb (2 * ε) (by linarith) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hs ε hε hεa K
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨Z, hZ, hBV⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  exact ⟨Z, hZ, hN₂ N (le_trans (le_max_right _ _) hN) Z hZ hBV⟩

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1
