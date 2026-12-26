import Mathlib

/-!
# Basis-Invariant Dirac Spinor Bilinears, Chirality, and Yang-Mills Spinor Current

Source: https://mathoverflow.net/q/128512 (question body).

The question asks for mathematically invariant definitions of spinorial quantities appearing in
physics (Dirac adjoint `ψ̄ = ψ† γ⁰`, chirality `γ⁵`, vector and axial currents, and the
non-Abelian Yang-Mills spinorial source current `J(ψ)`) for spinors `ψ ∈ S ⊗ V`.

We formalize the exact `4`-dimensional Weyl/chiral Dirac algebra over `ℂ`:
1. Lorentzian Clifford algebra relations `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} I_4` (`η = diag(1,-1,-1,-1)`),
   with Hermiticity `(γ⁰)ᴴ = γ⁰`, `(γ^k)ᴴ = -γ^k` (`k = 1, 2, 3`), and universal Dirac-adjoint
   intertwiner `γ⁰ (γ^μ)ᴴ γ⁰ = γ^μ` for all `μ ∈ Fin 4`.
2. Chirality operator `γ⁵ = i γ⁰ γ¹ γ² γ³`: `(γ⁵)² = I_4`, `(γ⁵)ᴴ = γ⁵`, anticommutation
   `γ⁵ γ^μ = -γ^μ γ⁵`, `tr(γ⁵) = 0`, and orthogonal chiral projectors `P_± = (I_4 ± γ⁵) / 2`
   (`P_+ + P_- = I_4`, `P_±² = P_±`, `P_+ P_- = P_- P_+ = 0`, `P_±ᴴ = P_±`, `tr(P_±) = 2`).
3. Lorentz Lie algebra generators `Σ^{μν} = (1 / 4) (γ^μ γ^ν - γ^ν γ^μ)`:
   - `(γ⁰ Σ^{μν})ᴴ = -(γ⁰ Σ^{μν})`, so the indefinite Dirac pairing `ψ̄ φ = ψᴴ γ⁰ φ` is
     infinitesimally `Spin(1,3)`-invariant (`diracPair ψ (Σ^{μν} φ) + diracPair (Σ^{μν} ψ) φ = 0`),
   - `[Σ^{μν}, γ⁵] = 0` (chiral splitting `S = S_+ ⊕ S_-` is `Spin(1,3)`-invariant).
4. Reality of physical currents: for all `ψ : Fin 4 → ℂ` and `μ ∈ Fin 4`,
   - scalar `ψ̄ ψ` is real,
   - pseudoscalar `i ψ̄ γ⁵ ψ` is real,
   - vector current `J^μ(ψ) = ψ̄ γ^μ ψ` is real (and `J^0(ψ) = ∑ |ψ_a|² ≥ 0`),
   - axial current `J_5^μ(ψ) = ψ̄ γ^μ γ⁵ ψ` is real.
5. Non-Abelian `U(m)` Yang-Mills spinor source current for `ψ : Fin m → Fin 4 → ℂ` and any
   skew-Hermitian generator `T : Matrix (Fin m) (Fin m) ℂ` (`Tᴴ = -T`):
   - `ymCurrent γ^μ T ψ = i ∑_{α,β} ψ_αᴴ γ⁰ γ^μ T_{αβ} ψ_β` is real,
   - covariant under every unitary gauge transformation `U ∈ U(m)` (`Uᴴ U = 1`):
     `ymCurrent (U T Uᴴ) (U ψ) = ymCurrent T ψ`.

Not formalized: global spin structures on curved Lorentzian 4-manifolds or bundle-valued
Dirac operators.

Credit: @yhay81
-/

namespace OMA.S_mo_128512

/-- Minkowski metric diagonal entries `η = (1, -1, -1, -1)`. -/
def eta : Fin 4 → ℂ := ![1, -1, -1, -1]

/-- Weyl/chiral representation of the Dirac gamma matrices `γ⁰, γ¹, γ², γ³`. -/
noncomputable def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | 1 => ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  | 2 => ![![0, 0, 0, -Complex.I], ![0, 0, Complex.I, 0], ![0, Complex.I, 0, 0], ![-Complex.I, 0, 0, 0]]
  | 3 => ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]]

/-- Chirality operator `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
noncomputable def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (gamma 0 * gamma 1 * gamma 2 * gamma 3)

/-- Chiral projectors `P_+ = (I + γ⁵) / 2` and `P_- = (I - γ⁵) / 2`. -/
noncomputable def projP : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + gamma5)

noncomputable def projM : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 - gamma5)

/-- Lorentz spinor Lie algebra generators `Σ^{μν} = (1 / 4) [γ^μ, γ^ν]`. -/
noncomputable def spinGen (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • (gamma μ * gamma ν - gamma ν * gamma μ)

/-- Indefinite Dirac inner product `ψ̄ φ = ψᴴ γ⁰ φ`. -/
noncomputable def diracPair (ψ φ : Fin 4 → ℂ) : ℂ :=
  dotProduct (star ψ) ((gamma 0).mulVec φ)

/-- Non-Abelian Yang-Mills spinorial current component `i ∑_{α,β} ψ_αᴴ γ⁰ γ^μ T_{αβ} ψ_β`. -/
noncomputable def ymCurrent {m : ℕ} (μ : Fin 4) (T : Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin m → Fin 4 → ℂ) : ℂ :=
  Complex.I * ∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) ((gamma 0 * gamma μ).mulVec (ψ β))

/-- Action of a gauge matrix `U : Mat_m(ℂ)` on `ψ ∈ ℂ^m ⊗ ℂ^4`. -/
noncomputable def gaugeAct {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin m → Fin 4 → ℂ) (α : Fin m) (a : Fin 4) : ℂ :=
  ∑ β : Fin m, U α β * ψ β a

theorem main : (∀ μ ν : Fin 4, gamma μ * gamma ν + gamma ν * gamma μ = (if μ = ν then 2 * eta μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧ ((gamma 0).conjTranspose = gamma 0 ∧ (∀ k : Fin 4, k ≠ 0 → (gamma k).conjTranspose = -gamma k) ∧ ∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ) ∧ (gamma5 = Matrix.diagonal ![-1, -1, 1, 1] ∧ gamma5 * gamma5 = 1 ∧ gamma5.conjTranspose = gamma5 ∧ (∀ μ : Fin 4, gamma5 * gamma μ = -(gamma μ * gamma5)) ∧ gamma5.trace = 0) ∧ (projP + projM = 1 ∧ projP * projP = projP ∧ projM * projM = projM ∧ projP * projM = 0 ∧ projM * projP = 0 ∧ projP.conjTranspose = projP ∧ projM.conjTranspose = projM ∧ projP.trace = 2 ∧ projM.trace = 2) ∧ (∀ μ ν : Fin 4, (gamma 0 * spinGen μ ν).conjTranspose = -(gamma 0 * spinGen μ ν) ∧ spinGen μ ν * gamma5 = gamma5 * spinGen μ ν ∧ ∀ ψ φ : Fin 4 → ℂ, diracPair ψ ((spinGen μ ν).mulVec φ) + diracPair ((spinGen μ ν).mulVec ψ) φ = 0) ∧ (∀ ψ : Fin 4 → ℂ, (diracPair ψ ψ).im = 0 ∧ (Complex.I * dotProduct (star ψ) ((gamma 0 * gamma5).mulVec ψ)).im = 0 ∧ (∀ μ : Fin 4, (dotProduct (star ψ) ((gamma 0 * gamma μ).mulVec ψ)).im = 0) ∧ (∀ μ : Fin 4, (dotProduct (star ψ) ((gamma 0 * gamma μ * gamma5).mulVec ψ)).im = 0) ∧ (dotProduct (star ψ) ((gamma 0 * gamma 0).mulVec ψ)).re = ∑ a : Fin 4, Complex.normSq (ψ a)) ∧ (∀ (m : ℕ) (μ : Fin 4) (T U : Matrix (Fin m) (Fin m) ℂ) (ψ : Fin m → Fin 4 → ℂ), T.conjTranspose = -T → U.conjTranspose * U = 1 → (ymCurrent μ T ψ).im = 0 ∧ ymCurrent μ (U * T * U.conjTranspose) (gaugeAct U ψ) = ymCurrent μ T ψ) := by sorry

end OMA.S_mo_128512
