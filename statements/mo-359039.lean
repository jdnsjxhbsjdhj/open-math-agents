import Mathlib

/-!
# Codimension arithmetic for the destabilized locus of rank n bundles

Source: https://mathoverflow.net/questions/359039
Credit: @Kay0k1

The question asks for the codimension of the complement of the stable locus in Bun_G on a curve of
genus g, and when it is at least 2. For G = GL_n the non stable locus is covered by the loci of
bundles that are extensions of a bundle of rank n2, degree d2 by a subbundle of rank n1, degree d1
with d1/n1 >= d2/n2. Taking as input the standard dimension count dim Bun_n = n^2 (g-1) and
dim of the extension stack = n1^2 (g-1) + n2^2 (g-1) + n1 n2 (g-1) + d2 n1 - d1 n2, main proves the
arithmetic: the codimension equals n1 n2 (g-1) + (d1 n2 - d2 n1), it is at least (n-1)(g-1) with
n = n1 + n2, and for g >= 2 it is at most 1 only when g = 2, n1 = n2 = 1 and d1 = d2, in which case
it equals 1. So in this model the codimension is at least 2 except for rank 2, genus 2 (even
degree). Scope: only the integer arithmetic of the dimension formula is formalized. The stacks,
the dimension formula itself and general reductive G are not formalized; they are inputs.
Partial fit (arithmetical model of the GL_n case).
-/

namespace OMA.S_mo_359039

def stratumCodim (g n₁ n₂ d₁ d₂ : ℤ) : ℤ :=
  (n₁ + n₂) ^ 2 * (g - 1)
    - (n₁ ^ 2 * (g - 1) + n₂ ^ 2 * (g - 1) + (n₁ * n₂ * (g - 1) + d₂ * n₁ - d₁ * n₂))

theorem main :
    ∀ g n₁ n₂ d₁ d₂ : ℤ, 2 ≤ g → 1 ≤ n₁ → 1 ≤ n₂ → d₂ * n₁ ≤ d₁ * n₂ →
      stratumCodim g n₁ n₂ d₁ d₂ = n₁ * n₂ * (g - 1) + (d₁ * n₂ - d₂ * n₁) ∧
      (n₁ + n₂ - 1) * (g - 1) ≤ stratumCodim g n₁ n₂ d₁ d₂ ∧
      (stratumCodim g n₁ n₂ d₁ d₂ ≤ 1 → g = 2 ∧ n₁ = 1 ∧ n₂ = 1 ∧ d₁ = d₂) ∧
      stratumCodim 2 1 1 d₁ d₁ = 1 := by
  sorry

end OMA.S_mo_359039
