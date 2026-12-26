import Mathlib

/-!
# Weyl ordering for the exponential model

Shuai Guo and Qingsheng Zhang, *Canonical quantum curve I*, Section 2.1,
the exponential-model commutation and symmetric-ordering identities.
https://arxiv.org/abs/2611.00997

In the logarithmic coordinate x, multiplication by X^a is multiplication
by exp(-a x), and the b-th power of the shift sends x to x - bℏ.
Symmetric multiplication by the two half-powers contributes the scalar
q^(-ab/2) with q = exp(-ℏ), as in the paper.
-/

namespace OMA.S_arxiv_2611_00997

noncomputable def mulExp (a : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  Complex.exp (-a * x) * f x

def shift (h : ℂ) (b : ℤ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  f (x - (b : ℂ) * h)

theorem main : ∀ (h : ℂ) (a b : ℤ) (f : ℂ → ℂ),
    (∀ x, shift h 1 (mulExp 1 f) x =
      Complex.exp h * mulExp 1 (shift h 1 f) x) ∧
    (∀ x, mulExp ((a : ℂ) / 2) (shift h b (mulExp ((a : ℂ) / 2) f)) x =
      Complex.exp ((a : ℂ) * (b : ℂ) * h / 2) * mulExp a (shift h b f) x) := by
  sorry

end OMA.S_arxiv_2611_00997
