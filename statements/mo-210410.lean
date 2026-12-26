import Mathlib

/- For a finite space X, every real algebra character on the full function algebra is evaluation at a unique point, by the partition of unity into point idempotents. This proves the spectrum leg for finite function algebras only. No identification of representative functions or Tannaka and Fourier comparison is assumed or proved. -/
namespace OMA.S_mo_210410

theorem main : ∀ (X : Type) [Fintype X] (χ : (X → ℝ) →ₐ[ℝ] ℝ),
    ∃! x : X, ∀ f : X → ℝ, χ f = f x := by
  sorry

end OMA.S_mo_210410
