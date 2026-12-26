import Mathlib

/-!
Source: https://mathoverflow.net/questions/443936
Credit: @Kay0k1

Finite pair groupoid after 1-truncation. Convolution on complex kernels is matrix multiplication and involution is conjugate transpose. Every kernel has a unique expansion in the arrow basis. No higher universal property or general completion is claimed.
-/

namespace OMA.S_mo_443936

theorem main :
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ),
    (∀ i j, (A * B) i j = ∑ k, A i k * B k j) ∧
    star (A * B) = star B * star A ∧
    ∃! c : I → I → ℂ, A = ∑ i, ∑ j, Matrix.single i j (c i j) := by
  sorry

end OMA.S_mo_443936
