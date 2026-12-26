import Mathlib

/-!
# Can binary codes beat the asymptotic Gilbert-Varshamov bound?

Source: https://arxiv.org/abs/2612.33935 (lefttosolve.com problem beat-gilbert-varshamov-binary).
Credit: @gityonghu687.

Let A2(n,d) be the largest number of words in {0,1}^n with pairwise Hamming distance at least d. The Gilbert-Varshamov bound gives (1/n) log2 A2(n, ceil(delta n)) >= 1 - H2(delta) - o(1) for 0 < delta < 1/2. Question: is there delta in (0,1/2) and epsilon > 0 such that (1/n) log2 A2(n, ceil(delta n)) >= 1 - H2(delta) + epsilon for infinitely many n? Codes may be nonlinear. Known: only polynomial-factor improvements (Jiang-Vardy 2004; Yuan-Zhu; Saglam 2026); asymptotic rate improvement known only for q >= 42/49-ary alphabets (Tsfasman-Vladut-Zink); upper bound MRRW LP bound.
-/

namespace OMA.S_beat_gilbert_varshamov_binary

-- Words of length n over the binary alphabet, as functions Fin n to Fin 2.
def Word (n : ℕ) := Fin n → Fin 2

-- Largest number of binary words of length n with pairwise Hamming distance at least d, as a real.
noncomputable def A2 (n d : ℕ) : ℝ := sSup {c : ℝ | ∃ S : Finset (Word n), (S.card : ℝ) = c ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d}

-- Binary entropy H2 delta = -delta log2 delta - (1-delta) log2 (1-delta).
noncomputable def H2 (δ : ℝ) : ℝ := -(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))

-- The distance parameter ceil(delta * n) as a natural number.
noncomputable def dOf (δ : ℝ) (n : ℕ) : ℕ := Int.toNat (Int.ceil (δ * (n : ℝ)))

theorem main : ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ ε > 0, ∃ᶠ (n : ℕ) in Filter.atTop, (1 / (n : ℝ)) * Real.logb 2 (A2 n (dOf δ n)) ≥ 1 - H2 δ + ε := by sorry

end OMA.S_beat_gilbert_varshamov_binary