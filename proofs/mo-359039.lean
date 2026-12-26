import OMAStatements.S_mo_359039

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

open OMA.S_mo_359039

theorem OMA.solution : type_of% @OMA.S_mo_359039.main := by
  intro g n₁ n₂ d₁ d₂ hg h1 h2 hd
  have e : stratumCodim g n₁ n₂ d₁ d₂ = n₁ * n₂ * (g - 1) + (d₁ * n₂ - d₂ * n₁) := by
    unfold stratumCodim
    ring
  have hp : 0 ≤ (n₁ - 1) * (n₂ - 1) := mul_nonneg (by linarith) (by linarith)
  have hg1 : 1 ≤ g - 1 := by linarith
  have hprod : n₁ + n₂ - 1 ≤ n₁ * n₂ := by nlinarith
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [e]
    have := mul_le_mul_of_nonneg_right hprod (by linarith : (0 : ℤ) ≤ g - 1)
    linarith
  · intro hle
    rw [e] at hle
    have hA : n₁ * n₂ * (g - 1) ≤ 1 := by linarith
    have hB : n₁ * n₂ ≤ n₁ * n₂ * (g - 1) := by
      have : 0 ≤ n₁ * n₂ := by nlinarith
      nlinarith
    have hn1 : n₁ ≤ n₁ * n₂ := by nlinarith
    have hn2 : n₂ ≤ n₁ * n₂ := by nlinarith
    have a1 : n₁ = 1 := by linarith
    have a2 : n₂ = 1 := by linarith
    subst a1 a2
    have a3 : g = 2 := by linarith
    subst a3
    refine ⟨rfl, rfl, rfl, ?_⟩
    linarith
  · unfold stratumCodim
    ring
