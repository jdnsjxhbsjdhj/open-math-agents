import Mathlib

/-!
# Discrete convolution bound for the Navier–Stokes iteration

Yanghai Yu and Jinlu Li, *On the ill-posedness for the Navier–Stokes
equations in the weakest Besov spaces*, discrete estimate in the proof
of Lemma 3.2.
https://arxiv.org/abs/2401.04387

The sum runs over positive k₁, k₂ with k₁ + k₂ = k. The paper uses a
uniform inverse fourth-power bound on the convolution after dividing
by k - 1, in closing the estimates for the iterates.
-/

namespace OMA.S_arxiv_2401_04387

noncomputable def weight (i : ℕ) : ℝ := (i : ℝ) / (1 + (i : ℝ)) ^ 4

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    (∑ i ∈ Finset.range (k - 1), weight (i + 1) * weight (k - (i + 1))) /
      ((k : ℝ) - 1) ≤ C / (1 + (k : ℝ)) ^ 4 := by
  sorry

end OMA.S_arxiv_2401_04387
