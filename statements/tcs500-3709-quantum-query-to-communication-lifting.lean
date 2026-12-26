import Mathlib

namespace OMA.S_tcs500_3709_quantum_query_to_communication_lifting

/-- Bitwise XOR of two Boolean inputs (the constant-size 2-bit XOR gadget applied coordinatewise). -/
def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

/-- Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `{0, 1}^n`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, f x * chi S x) / (2 : ℝ) ^ n

/--
Spectral approximate-rank lifting theorem for the constant-size XOR gadget:
for any `n : ℕ`, any function `f : {0, 1}^n → ℝ`, any collection `𝒮` of Fourier characters
with `|f̂(S)| ≥ δ ≥ 0`, and any rank-`r` bilinear approximation
`G(x, y) = ∑_{k < r} a_k(x) b_k(y)` within pointwise error `ε ≥ 0` of the XOR-lifted
communication matrix `f(x ⊕ y)`, the rank `r` satisfies `|𝒮| * δ^2 ≤ r * δ^2 + ε^2`.
In particular, setting `ε = 0` yields exact rank lifting (`rank(M_{f ∘ ⊕}) ≥ |supp(f̂)|`),
and for `ε > 0` it lifts heavy Fourier spectra directly to approximate-rank lower bounds.
-/
theorem main :
    ∀ (n r : ℕ) (f : (Fin n → Bool) → ℝ) (𝒮 : Finset (Finset (Fin n))) (δ ε : ℝ)
      (a b : Fin r → (Fin n → Bool) → ℝ),
      0 ≤ δ →
      0 ≤ ε →
      (∀ S ∈ 𝒮, δ ≤ |fourierCoeff f S|) →
      (∀ x y : Fin n → Bool, |f (xorVec x y) - ∑ k : Fin r, a k x * b k y| ≤ ε) →
      (𝒮.card : ℝ) * δ ^ 2 ≤ (r : ℝ) * δ ^ 2 + ε ^ 2 := by
  sorry

end OMA.S_tcs500_3709_quantum_query_to_communication_lifting
