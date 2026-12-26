import Mathlib

/-!
# First homological cancellation for the MHD linearization

Gennaro Ciampa and Renato Lucà, *Magnetic relaxation for the MHD equations via
the stable manifold method*, equation (3.14) in the proof of Theorem 3.1.
https://arxiv.org/abs/2607.21328

The computation is an identity in the ring of operators under composition, with
Δ and its two-sided inverse on the zero-average space. Adding the commutator
with the homological correction K to L cancels both off-diagonal entries.
-/

namespace OMA.S_arxiv_2607_21328

def linearization {R : Type*} [Ring R] (Δ p q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![Δ, p + q; p - q, 0]

def correction {R : Type*} [Ring R] (δ p q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -(δ * (p + q)); (p - q) * δ, 0]

theorem main : ∀ {R : Type*} [Ring R] (Δ δ p q : R),
    Δ * δ = 1 → δ * Δ = 1 →
    let L := linearization Δ p q
    let K := correction δ p q
    let M₁ := p * p * δ + δ * p * p
    let M₂ := -2 * (p * δ * p)
    let L₁ := q * (p - q) * δ - p * q * δ + δ * q * (p - q) - δ * p * q
    let L₂ := 2 * (q * δ * (p + q)) - 2 * (p * δ * q)
    L + (L * K - K * L) = !![Δ, 0; 0, 0] + !![M₁, 0; 0, M₂] + !![L₁, 0; 0, L₂] := by
  sorry

end OMA.S_arxiv_2607_21328
