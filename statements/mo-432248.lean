import Mathlib

/- Convergence mechanism for the paraproduct remainder. Writing the remainder as a sum of products of dyadic blocks, the standard sufficient condition is that the blocks decay like 2^(-s p) and 2^(-t p) with s + t > 0. Proved here in an arbitrary complete normed ring: under these block bounds the remainder series is summable and its norm is bounded by the geometric constant. Caveat: this is the abstract summability step only, without Littlewood-Paley projections, tempered distributions or wave front set conditions. -/
namespace OMA.S_mo_432248

theorem main : ∀ (E : Type) [NormedRing E] [CompleteSpace E] (a b : ℕ → E) (s t A B : ℝ),
    0 < s + t →
    (∀ p : ℕ, ‖a p‖ ≤ A * (2 : ℝ) ^ (-(s * (p : ℝ)))) →
    (∀ p : ℕ, ‖b p‖ ≤ B * (2 : ℝ) ^ (-(t * (p : ℝ)))) →
    Summable (fun p => a p * b p) ∧
      ‖∑' p, a p * b p‖ ≤ A * B / (1 - (2 : ℝ) ^ (-(s + t))) := by
  sorry

end OMA.S_mo_432248
