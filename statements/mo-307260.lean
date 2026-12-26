import Mathlib

/-!
# Twisted Chern–Simons Gauge Transformation, Curvature Covariance, and Wess–Zumino Term

Source: https://mathoverflow.net/q/307260 (question body and comments C1–C5).

For a principal `G`-bundle over a closed 3-manifold `M` with connection 1-form `A ∈ Ω¹(M; g)`
and curvature `F = dA + A ∧ A`, the Chern–Simons action is
`S[A] = (k / (4π)) ∫_M Tr(A ∧ dA + (2/3) A ∧ A ∧ A)`.
Under a gauge transformation `U : M → G`, the connection transforms as
`A[U] = U⁻¹ dU + U⁻¹ A U`, and the action transforms by
`S[A[U]] = S[A] - (k / (12π)) ∫_M Tr((U⁻¹ dU)³)` (modulo exact terms), while the Wess–Zumino
term lies in `2πℤ` so `exp(i S[A[U]]) = exp(i S[A])`.

We formalize algebraically (for any matrix dimension `n : ℕ` over `ℂ`, using alternating sums over
`Equiv.Perm (Fin 3)` for wedge products of 1-forms and 2-forms):
1. **Maurer–Cartan equation:** For `θ_i = U⁻¹ ∂_i U` with Schwarz-symmetric `∂_i ∂_j U = ∂_j ∂_i U`,
   `∂_i θ_j - ∂_j θ_i = -(θ_i θ_j - θ_j θ_i)`.
2. **Gauge covariance of curvature:** For `A'_i = θ_i + U⁻¹ A_i U` with derivative
   `∂_i A'_j` derived by the Leibniz rule and `d(U⁻¹) = -U⁻¹ (dU) U⁻¹`,
   `F(A')_{ij} = U⁻¹ F(A)_{ij} U`, and hence flatness is gauge-invariant (`F(A) = 0 ↔ F(A') = 0`).
3. **Exact Chern–Simons 3-form gauge variation:**
   `cs3(A', DA') = cs3(A, DA) - (1/3) wzw3(θ) - dExact(θ, B, Dθ, DB)`,
   where `B_i = U⁻¹ A_i U` and `dExact = ∑_σ sgn(σ) tr(Dθ_{σ0, σ1} B_{σ2} + θ_{σ1} DB_{σ0, σ2})`
   represents the exact 3-form `d Tr(U⁻¹ dU ∧ U⁻¹ A U)`.
4. **Path-integral phase invariance:** For any `k, m : ℤ`, `exp(i (S + 2π k m)) = exp(i S)`,
   and for the unit `SU(2)` Maurer–Cartan basis (`wzw3 = 12`), `-(k / (12π)) * (12 * (-2π²)) = 2π k`.

Not formalized: integration of differential forms on a general closed 3-manifold `M`,
the homotopy isomorphism `π₃(G) ≅ ℤ`, or the twisted/covariant-derivative variant `U⁻¹ D_a U`
asked about in the second half of the thread.

Credit: @yhay81
-/

namespace OMA.S_mo_307260

/-- Curvature 2-form components `F_{ij} = ∂_i A_j - ∂_j A_i + [A_i, A_j]`. -/
def curv2 {n : ℕ} (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (i j : Fin 3) : Matrix (Fin n) (Fin n) ℂ :=
  DA i j - DA j i + A i * A j - A j * A i

/-- Chern–Simons 3-form component `∑_σ sgn(σ) tr(A_{σ0} ∂_{σ1} A_{σ2} + (2/3) A_{σ0} A_{σ1} A_{σ2})`. -/
noncomputable def cs3 {n : ℕ} (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (A (σ 0) * DA (σ 1) (σ 2) + (2 / 3 : ℂ) • (A (σ 0) * A (σ 1) * A (σ 2))).trace

/-- Wess–Zumino 3-form component `∑_σ sgn(σ) tr(θ_{σ0} θ_{σ1} θ_{σ2})`. -/
noncomputable def wzw3 {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (θ (σ 0) * θ (σ 1) * θ (σ 2)).trace

/-- Exterior derivative component `d tr(θ ∧ B) = ∑_σ sgn(σ) tr(∂_{σ0} θ_{σ1} B_{σ2} + θ_{σ1} ∂_{σ0} B_{σ2})`. -/
noncomputable def dTrWedge {n : ℕ} (θ B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ DB : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (Dθ (σ 0) (σ 1) * B (σ 2) + θ (σ 1) * DB (σ 0) (σ 2)).trace

theorem main : ∀ (n : ℕ) (U Uinv : Matrix (Fin n) (Fin n) ℂ) (DU : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (DDU : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (DA : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (S : ℝ) (k m : ℤ), Uinv * U = 1 → U * Uinv = 1 → (∀ i j, DDU i j = DDU j i) → (let θ := fun i => Uinv * DU i; let Dθ := fun i j => -(Uinv * DU i * Uinv * DU j) + Uinv * DDU i j; let B := fun i => Uinv * A i * U; let DB := fun i j => -(Uinv * DU i * Uinv * A j * U) + Uinv * DA i j * U + Uinv * A j * DU i; let A' := fun i => θ i + B i; let DA' := fun i j => Dθ i j + DB i j; (∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) ∧ (∀ i j, curv2 A' DA' i j = Uinv * curv2 A DA i j * U) ∧ ((∀ i j, curv2 A DA i j = 0) ↔ (∀ i j, curv2 A' DA' i j = 0)) ∧ (cs3 A' DA' = cs3 A DA - (1 / 3 : ℂ) * wzw3 θ - dTrWedge θ B Dθ DB) ∧ (Complex.exp (Complex.I * ((S + 2 * Real.pi * (k : ℝ) * (m : ℝ) : ℝ) : ℂ)) = Complex.exp (Complex.I * (S : ℂ))) ∧ (-(k : ℝ) / (12 * Real.pi) * (12 * (-(2 * Real.pi ^ 2))) = 2 * Real.pi * (k : ℝ))) := by sorry

end OMA.S_mo_307260
