import Mathlib

/-!
# The quantum dilogarithm in the canonical cocycle of a quantum Borel subalgebra

Source: https://mathoverflow.net/questions/85774
Credit: @Kay0k1

The post asks whether the quantum dilogarithm is related to the cohomology of quantum groups.

For a bialgebra `H` the operator `V (a ⊗ b) = Δ(a) (1 ⊗ b)` on `H ⊗ H` satisfies the pentagon equation
`V₂₃ V₁₂ = V₁₂ V₁₃ V₂₃`, a non-commutative cocycle condition in three tensor factors which expresses the
coassociativity of `Δ`. The theorem computes this cocycle for the Borel part of the quantum group of
`sl₂`, with generators `x`, `g`, `g⁻¹` and relation `g x = q x g`: it is the product of a Gaussian factor
and of the quantum dilogarithm.
1. The quantum dilogarithm `Ψ(z) = ∑ zⁿ / ((1 - q) ⋯ (1 - qⁿ))` is the unique power series with constant
   term `1` and `(1 - z) Ψ(z) = Ψ(q z)`.
2. The operator `V` of every bialgebra satisfies the pentagon equation.
3. The quantum Borel bialgebra exists, with basis `x ^ m g ^ j`.
4. In it, `V = Ψ(∂ ⊗ x) ∘ Γ`. Here `Γ (x ^ m g ^ j ⊗ b) = x ^ m g ^ j ⊗ g ^ j b` is the Gaussian factor and
   `∂` is the `q`-derivative `x ^ m g ^ j ↦ (1 - q ^ m) x ^ (m - 1) g ^ (j + 1)`. The series has only
   finitely many nonzero terms on each vector.
-/

namespace OMA.S_mo_85774

open TensorProduct Module

section

variable {K : Type} [Field K]

/-- The quantum dilogarithm, as a formal power series. -/
noncomputable def dilog (q : K) : PowerSeries K :=
  PowerSeries.mk fun n => (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹

section

variable (K) (H : Type) [Ring H] [Bialgebra K H]

/-- The canonical operator `a ⊗ b ↦ Δ(a) (1 ⊗ b)`. -/
noncomputable def fusion : H ⊗[K] H →ₗ[K] H ⊗[K] H :=
  TensorProduct.lift ((LinearMap.mul K (H ⊗[K] H)).compl₁₂ Coalgebra.comul (TensorProduct.mk K H H 1))

/-- `V` acting on the last two factors. -/
noncomputable def V₂₃ : H ⊗[K] (H ⊗[K] H) →ₗ[K] H ⊗[K] (H ⊗[K] H) := (fusion K H).lTensor H

/-- `V` acting on the first two factors. -/
noncomputable def V₁₂ : H ⊗[K] (H ⊗[K] H) →ₗ[K] H ⊗[K] (H ⊗[K] H) :=
  (TensorProduct.assoc K H H H).toLinearMap ∘ₗ (fusion K H).rTensor H ∘ₗ
    (TensorProduct.assoc K H H H).symm.toLinearMap

/-- The exchange of the last two factors. -/
noncomputable def swap₂₃ : H ⊗[K] (H ⊗[K] H) →ₗ[K] H ⊗[K] (H ⊗[K] H) :=
  (TensorProduct.comm K H H).toLinearMap.lTensor H

/-- `V` acting on the first and the last factor. -/
noncomputable def V₁₃ : H ⊗[K] (H ⊗[K] H) →ₗ[K] H ⊗[K] (H ⊗[K] H) :=
  swap₂₃ K H ∘ₗ V₁₂ K H ∘ₗ swap₂₃ K H

end

/-- The Borel part of the quantum group of `sl₂`, with its basis of ordered monomials. -/
structure QuantumBorel (q : K) (H : Type) [Ring H] [Bialgebra K H] where
  g : Hˣ
  x : H
  rel : g * x = q • (x * g)
  comul_g : Coalgebra.comul (R := K) (g : H) = (g : H) ⊗ₜ[K] (g : H)
  comul_x : Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + (g : H) ⊗ₜ[K] x
  basis : Basis (ℕ × ℤ) K H
  basis_eq : ∀ m j, basis (m, j) = x ^ m * ((g ^ j : Hˣ) : H)

namespace QuantumBorel

variable {q : K} {H : Type} [Ring H] [Bialgebra K H] (B : QuantumBorel q H)

/-- The `q`-derivative `x ^ m g ^ j ↦ (1 - q ^ m) x ^ (m - 1) g ^ (j + 1)`. -/
noncomputable def der : H →ₗ[K] H :=
  B.basis.constr K fun i => (1 - q ^ i.1) • B.basis (i.1 - 1, i.2 + 1)

/-- The Gaussian factor `x ^ m g ^ j ⊗ b ↦ x ^ m g ^ j ⊗ g ^ j b`. -/
noncomputable def gauss : H ⊗[K] H →ₗ[K] H ⊗[K] H :=
  TensorProduct.lift (B.basis.constr K fun i =>
    TensorProduct.mk K H H (B.basis i) ∘ₗ LinearMap.mulLeft K ((B.g ^ i.2 : Hˣ) : H))

/-- The argument `∂ ⊗ x` of the quantum dilogarithm. -/
noncomputable def arg : Module.End K (H ⊗[K] H) :=
  TensorProduct.map B.der (LinearMap.mulLeft K B.x)

end QuantumBorel

end

theorem main : ∀ (K : Type) [Field K] (q : K), q ≠ 0 → (∀ n : ℕ, q ^ (n + 1) ≠ 1) →
    (∀ f : PowerSeries K, (PowerSeries.constantCoeff f = 1 ∧
      (1 - PowerSeries.X) * f = PowerSeries.rescale q f) ↔ f = dilog q) ∧
    (∀ (H : Type) [Ring H] [Bialgebra K H], V₂₃ K H ∘ₗ V₁₂ K H = V₁₂ K H ∘ₗ V₁₃ K H ∘ₗ V₂₃ K H) ∧
    (∃ (H : Type) (_ : Ring H) (_ : Bialgebra K H), Nonempty (QuantumBorel q H)) ∧
    ∀ (H : Type) [Ring H] [Bialgebra K H] (B : QuantumBorel q H) (t : H ⊗[K] H),
      ∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H t =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss t) := by
  sorry

end OMA.S_mo_85774
