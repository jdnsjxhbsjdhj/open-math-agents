import Mathlib

/-!
# Mathematical Foundations of Hamiltonian Monte Carlo (HMC)

Source: https://mathoverflow.net/questions/403931
Reference: The core mathematical pillars of Hamiltonian Monte Carlo identified in the accepted
answer: (1) conservation of the Hamiltonian along Hamiltonian flows, (2) time-reversibility and
involutivity of the Störmer–Verlet (leapfrog) integrator under momentum reversal, (3) conservation
of the canonical symplectic form and Liouville phase-space volume form by leapfrog steps, and
(4) exact Metropolis–Hastings detailed balance preserving the canonical Gibbs–Boltzmann density
`exp(-H)`.
-/

namespace OMA.S_mo_403931

/-- Continuous linear map `w ↦ ∑ i, v i * w i` representing the Euclidean inner product with `v`. -/
noncomputable def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) i

/-- Momentum-kick map `(q, p) ↦ (q, p - h • g(q))` in phase space `ℝⁿ × ℝⁿ`. -/
def kick {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ)
    (qp : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (qp.1, qp.2 - h • g qp.1)

/-- Position-drift map `(q, p) ↦ (q + ε • p, p)` in phase space `ℝⁿ × ℝⁿ`. -/
def drift {n : ℕ} (ε : ℝ)
    (qp : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (qp.1 + ε • qp.2, qp.2)

/-- Single Störmer–Verlet (leapfrog) step `K_{ε/2} ∘ D_ε ∘ K_{ε/2}`. -/
noncomputable def leapfrog {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ)
    (qp : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  kick g (ε / 2) (drift ε (kick g (ε / 2) qp))

/-- Momentum reversal involution `R(q, p) = (q, -p)`. -/
def momFlip {n : ℕ} (qp : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (qp.1, -qp.2)

/-- Standard `2n × 2n` symplectic matrix `Jₙ = [[0, Iₙ], [-Iₙ, 0]]`. -/
def stdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Jacobian matrix `[[Iₙ, 0], [-h H, Iₙ]]` of a momentum kick with Hessian `H`. -/
def kickMat {n : ℕ} (h : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (-h • H) 1

/-- Jacobian matrix `[[Iₙ, ε Iₙ], [0, Iₙ]]` of a position drift of step size `ε`. -/
def driftMat (n : ℕ) (ε : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 (ε • 1) 0 1

/-- Jacobian matrix of a single leapfrog step with Hessians `H₁, H₂` at the initial and final
positions. -/
noncomputable def leapfrogMat {n : ℕ} (ε : ℝ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  kickMat (ε / 2) H₂ * driftMat n ε * kickMat (ε / 2) H₁

/-- Metropolis–Hastings acceptance probability `min(1, exp(H(x) - H(T(x))))`. -/
noncomputable def mhAccept {X : Type*} (H : X → ℝ) (T : X → X) (x : X) : ℝ :=
  min 1 (Real.exp (H x - H (T x)))

theorem main :
    -- (1) Exact energy conservation along continuous Hamiltonian trajectories
    (∀ (n : ℕ) (U : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
      (q p : ℝ → Fin n → ℝ),
      (∀ x, HasFDerivAt U (dotCLM (g x)) x) →
      (∀ t, HasDerivAt q (p t) t) →
      (∀ t, HasDerivAt p (-g (q t)) t) →
      ∀ t : ℝ,
        U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2 =
          U (q 0) + (1 / 2 : ℝ) * ∑ i : Fin n, (p 0 i) ^ 2) ∧
    -- (2) Time-reversibility and involutivity of L-step leapfrog composed with momentum flip
    (∀ (n : ℕ) (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (L : ℕ)
      (qp : (Fin n → ℝ) × (Fin n → ℝ)),
      let T := momFlip ∘ (leapfrog g ε)^[L]
      T (T qp) = qp) ∧
    -- (3) Exact symplecticity and Liouville volume preservation (det = 1) of leapfrog Jacobians
    (∀ (n : ℕ) (ε : ℝ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ),
      H₁.transpose = H₁ → H₂.transpose = H₂ →
      let M := leapfrogMat ε H₁ H₂
      M.transpose * stdJ n * M = stdJ n ∧ M.det = 1) ∧
    -- (4) Exact Metropolis-Hastings detailed balance for any involutive proposal T
    (∀ (X : Type) (H : X → ℝ) (T : X → X),
      (∀ x, T (T x) = x) →
      ∀ x : X,
        Real.exp (-H x) * mhAccept H T x = Real.exp (-H (T x)) * mhAccept H T (T x)) := by
  sorry

end OMA.S_mo_403931
